/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership.Scan
public import MathlibExt.Computability.Complexity

/-!
# The passes of the permanent verifier

A state of the verifier (`St`) is six components: a binary counter, the matrix entry bits, the
certificate bits, a row marker, a used-column vector and two flags. Each pass is a symbol scan on
the raw form of a state:

* `rawA` decrements the counter and appends one bit to the row marker and one `false` to the
  used-column vector (`rawA_encode`);
* `rawB` reads one matrix entry and one certificate bit, rotates the row marker and the
  used-column vector, and updates the flags (`rawB_encode`);
* `raw1` builds the first state from the matrix input and the certificate (`raw1_delimit`);
* `rawF` reads the verdict off a final state (`rawF_encode`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan)

/-- If a state $q$ goes back to $q$ on every bit symbol `some b` and outputs `some b`, then from
$q$ a block of bit symbols followed by `none` is output unchanged, followed by the output of the
transition from $q$ on `none` and by the output from the state that transition reaches. -/
theorem sout_block {Q : Type} {step : Q → Option Bool → Q × List (Option Bool)} {q : Q}
    (h : ∀ b, step q (some b) = (q, [some b])) (l : List Bool) (r : List (Option Bool)) :
    sout step q (l.map some ++ none :: r) =
      l.map some ++ (step q none).2 ++ sout step (step q none).1 r ∧
    sfin step q (l.map some ++ none :: r) = sfin step (step q none).1 r := by
  obtain ⟨h1, h2⟩ := sout_copy h l
  simp [sout_append, sfin_append, h1, h2]

/-- If a state $q$ goes back to $q$ on every symbol and outputs that symbol, then from $q$ every
list of symbols is output unchanged and the final state is $q$. -/
theorem sout_all {Q : Type} {step : Q → Option Bool → Q × List (Option Bool)} {q : Q}
    (h : ∀ s, step q s = (q, [s])) (l : List (Option Bool)) :
    sout step q l = l ∧ sfin step q l = q := by
  induction l with
  | nil => simp
  | cons s l ih => simp [h, ih]

/-- **Verifier states.** A state of the permanent verifier consists of five bit strings `c`, `E`,
`M`, `Y`, `X` and two booleans `ok` and `seen`. -/
structure St where
  /-- The binary counter (little-endian), counting down the dimension. -/
  c : List Bool
  /-- The matrix entry bits still to be read, row-major. -/
  E : List Bool
  /-- The certificate bits still to be read. -/
  M : List Bool
  /-- The row marker, rotated by one at each entry; its `true` marks the last column. -/
  Y : List Bool
  /-- The used-column vector, rotated by one at each entry. -/
  X : List Bool
  /-- The conjunction of all checks so far. -/
  ok : Bool
  /-- Whether the current certificate row has had a `true`. -/
  seen : Bool

/-- **Raw form of a verifier state.** The raw form of the symbol form of the components `c`, `E`,
`M`, `Y`, `X` and of the two-bit string `[ok, seen]` of a verifier state, in this order. -/
def encode (st : St) : List Bool :=
  enc (encC [st.c, st.E, st.M, st.Y, st.X, [st.ok, st.seen]])

/-! ### Loop B: one matrix entry -/

/-- **States of the entry scan.** The states of the symbol transducer `stepB`; their arguments
are the bits that the transducer has read and still needs. -/
inductive QB
  | cpy
  | e0
  | er (e : Bool)
  | m0 (e : Bool)
  | mr (m b : Bool)
  | y0 (m b : Bool)
  | yr (m b c : Bool)
  | x0 (m b c : Bool)
  | xr (m b c y : Bool)
  | f0 (m b c : Bool)
  | f1 (m b c ok : Bool)
  | f2 (ok seen : Bool)
  | tail
  deriving DecidableEq, Fintype

/-- **Flags after one entry.** For booleans $m$, $b$, $c$, $\mathit{ok}$ and $\mathit{seen}$, the
pair whose first component is
$\mathit{ok} \wedge \neg(b \vee (m \wedge \mathit{seen}) \vee (c \wedge \neg(\mathit{seen} \vee
m)))$ and whose second component is $\mathrm{false}$ if $c$ is true and $\mathit{seen} \vee m$
otherwise. -/
def flagsB (m b c ok seen : Bool) : Bool × Bool :=
  (ok && !(b || (m && seen) || (c && !(seen || m))), if c then false else seen || m)

/-- **Transitions of the entry scan.** The transition function of a symbol transducer reading the
symbol form of a verifier state. State `cpy` copies symbols and moves to `e0` at a separator. In
`e0` a separator moves to `tail`, emitting it; a bit $e$ is dropped and the rest of that component
is copied (`er e`). In `m0 e` a bit $m$ is dropped and the rest copied, recording $m$ and
$b = m \wedge \neg e$ (`mr m b`); a separator records $m = \mathrm{false}$ and
$b = \mathrm{true}$. In `y0 m b` a bit $c$ is dropped and the rest copied, and the separator
ending that component is preceded by `some c` (`yr m b c`); a separator records
$b = \mathrm{true}$ and $c = \mathrm{false}$. In `x0 m b c` a bit $x$ is dropped and the rest
copied, $b$ becomes $b \vee (m \wedge x)$, and the separator ending that component is preceded by
`some (x || m)` (`xr`); a separator records $b = \mathrm{true}$. In `f0` and `f1` the bits
$\mathit{ok}$ and $\mathit{seen}$ are dropped, and the separator after them in `f2` is emitted
after the two bits of `flagsB m b c ok seen`. A separator in `f0` or `f1`, or a bit in `f2`, is
copied and moves to `tail`, which copies every symbol. -/
def stepB : QB → Option Bool → QB × List (Option Bool)
  | .cpy, some x => (.cpy, [some x])
  | .cpy, none => (.e0, [none])
  | .e0, some e => (.er e, [])
  | .e0, none => (.tail, [none])
  | .er e, some x => (.er e, [some x])
  | .er e, none => (.m0 e, [none])
  | .m0 e, some m => (.mr m (m && !e), [])
  | .m0 _, none => (.y0 false true, [none])
  | .mr m b, some x => (.mr m b, [some x])
  | .mr m b, none => (.y0 m b, [none])
  | .y0 m b, some c => (.yr m b c, [])
  | .y0 m _, none => (.x0 m true false, [none])
  | .yr m b c, some x => (.yr m b c, [some x])
  | .yr m b c, none => (.x0 m b c, [some c, none])
  | .x0 m b c, some x => (.xr m (b || (m && x)) c (x || m), [])
  | .x0 m _ c, none => (.f0 m true c, [none])
  | .xr m b c y, some x => (.xr m b c y, [some x])
  | .xr m b c y, none => (.f0 m b c, [some y, none])
  | .f0 m b c, some ok => (.f1 m b c ok, [])
  | .f0 _ _ _, none => (.tail, [none])
  | .f1 m b c ok, some seen => (.f2 (flagsB m b c ok seen).1 (flagsB m b c ok seen).2, [])
  | .f1 _ _ _ _, none => (.tail, [none])
  | .f2 ok seen, none => (.tail, [some ok, some seen, none])
  | .f2 _ _, some x => (.tail, [some x])
  | .tail, s => (.tail, [s])

/-- **Potential of the entry scan.** $6$ on the states `x0` and `xr`, $4$ on `f0`, `f1` and `f2`,
$0$ on `tail` and $8$ on every other state. -/
def potB : QB → ℕ
  | .x0 .. | .xr .. => 6
  | .f0 .. | .f1 .. | .f2 .. => 4
  | .tail => 0
  | _ => 8

/-- Every transition of the entry scan satisfies the potential inequality of `lift_length_le`
for `potB`. -/
theorem stepB_bound (q : QB) (s : Option Bool) :
    (enc (stepB q s).2).length + potB (stepB q s).1 ≤ rl s + potB q := by
  cases q <;> rcases s with _ | _ | _ <;> simp [stepB, potB, rl]

/-- **One entry of loop B.** On a verifier state whose entry string `E` is empty, the identity.
Otherwise, with $e$ the first entry bit: the first bit $m$ of `M` (taken as $\mathrm{false}$ if
`M` is empty), the first bit $c$ of `Y` (taken as $\mathrm{false}$ if `Y` is empty) and the first
bit $x$ of `X` are removed; $c$ is appended to `Y` and $x \vee m$ to `X` when those are nonempty;
`c` is kept; and `ok`, `seen` become `flagsB m b c ok seen`, where $b$ is true when $m \wedge
\neg e$, when $m \wedge x$, or when `M`, `Y` or `X` is empty. -/
def absB (st : St) : St :=
  match st.E with
  | [] => st
  | e :: E =>
    let p : Bool × List Bool × Bool :=
      match st.M with
      | [] => (false, [], true)
      | m :: M => (m, M, m && !e)
    let q : Bool × List Bool × Bool :=
      match st.Y with
      | [] => (false, [], true)
      | c :: Y => (c, Y ++ [c], p.2.2)
    let r : List Bool × Bool :=
      match st.X with
      | [] => ([], true)
      | x :: X => (X ++ [x || p.1], q.2.2 || (p.1 && x))
    { c := st.c, E := E, M := p.2.1, Y := q.2.1, X := r.1,
      ok := (flagsB p.1 r.2 q.1 st.ok st.seen).1, seen := (flagsB p.1 r.2 q.1 st.ok st.seen).2 }

theorem tail_copy (l : List (Option Bool)) :
    sout stepB .tail l = l ∧ sfin stepB .tail l = .tail :=
  sout_all (fun s => by cases s <;> rfl) l

section
variable (l : List Bool) (r : List (Option Bool))
@[simp] theorem soB_cpy : sout stepB .cpy (l.map some ++ none :: r) =
    l.map some ++ none :: sout stepB .e0 r := by
  simp [(sout_block (step := stepB) (q := QB.cpy) (fun _ => rfl) l r).1, stepB]
@[simp] theorem sfB_cpy : sfin stepB .cpy (l.map some ++ none :: r) = sfin stepB .e0 r :=
  (sout_block (fun _ => rfl) l r).2
@[simp] theorem soB_er (e : Bool) : sout stepB (.er e) (l.map some ++ none :: r) =
    l.map some ++ none :: sout stepB (.m0 e) r := by
  simp [(sout_block (step := stepB) (q := QB.er e) (fun _ => rfl) l r).1, stepB]
@[simp] theorem sfB_er (e : Bool) :
    sfin stepB (.er e) (l.map some ++ none :: r) = sfin stepB (.m0 e) r :=
  (sout_block (q := QB.er e) (fun _ => rfl) l r).2
@[simp] theorem soB_mr (m b : Bool) : sout stepB (.mr m b) (l.map some ++ none :: r) =
    l.map some ++ none :: sout stepB (.y0 m b) r := by
  simp [(sout_block (step := stepB) (q := QB.mr m b) (fun _ => rfl) l r).1, stepB]
@[simp] theorem sfB_mr (m b : Bool) :
    sfin stepB (.mr m b) (l.map some ++ none :: r) = sfin stepB (.y0 m b) r :=
  (sout_block (q := QB.mr m b) (fun _ => rfl) l r).2
@[simp] theorem soB_yr (m b c : Bool) : sout stepB (.yr m b c) (l.map some ++ none :: r) =
    l.map some ++ some c :: none :: sout stepB (.x0 m b c) r := by
  simp [(sout_block (step := stepB) (q := QB.yr m b c) (fun _ => rfl) l r).1, stepB]
@[simp] theorem sfB_yr (m b c : Bool) :
    sfin stepB (.yr m b c) (l.map some ++ none :: r) = sfin stepB (.x0 m b c) r :=
  (sout_block (q := QB.yr m b c) (fun _ => rfl) l r).2
@[simp] theorem soB_xr (m b c y : Bool) : sout stepB (.xr m b c y) (l.map some ++ none :: r) =
    l.map some ++ some y :: none :: sout stepB (.f0 m b c) r := by
  simp [(sout_block (step := stepB) (q := QB.xr m b c y) (fun _ => rfl) l r).1, stepB]
@[simp] theorem sfB_xr (m b c y : Bool) :
    sfin stepB (.xr m b c y) (l.map some ++ none :: r) = sfin stepB (.f0 m b c) r :=
  (sout_block (q := QB.xr m b c y) (fun _ => rfl) l r).2
end

/-- From `cpy`, the entry scan outputs on the symbol form of a verifier state the symbol form of
its image under `absB`, and ends in `tail`. -/
theorem sout_stepB (st : St) :
    sout stepB .cpy (encC [st.c, st.E, st.M, st.Y, st.X, [st.ok, st.seen]]) =
      encC [(absB st).c, (absB st).E, (absB st).M, (absB st).Y, (absB st).X,
        [(absB st).ok, (absB st).seen]] ∧
    sfin stepB .cpy (encC [st.c, st.E, st.M, st.Y, st.X, [st.ok, st.seen]]) = .tail := by
  obtain ⟨c, E, M, Y, X, ok, seen⟩ := st
  cases E with
  | nil => simp [stepB, absB, (tail_copy _).1, (tail_copy _).2]
  | cons e E =>
    cases M <;> cases Y <;> cases X <;> simp [stepB, absB]

/-- **The raw entry step.** The raw scan of the entry scan `stepB` from `cpy`, with empty final
output. -/
def rawB : List Bool → List Bool := lift stepB (fun _ => []) .cpy

/-- On the raw form of a verifier state, the raw entry step computes the raw form of its image
under `absB`. -/
theorem rawB_encode (st : St) : rawB (encode st) = encode (absB st) := by
  rw [rawB, encode, lift_enc, (sout_stepB st).1, encode, List.append_nil]

/-- The raw entry step lengthens a bit string by at most $8$ bits. -/
theorem rawB_length_le (x : List Bool) : (rawB x).length ≤ x.length + 8 := by
  simpa [rawB, potB] using
    lift_length_le stepB (fun _ => []) potB 0 stepB_bound (fun _ => by simp) .cpy x

/-! ### Loop A: one unit of the dimension -/

/-- **Decrement of a binary numeral.** On a little-endian bit string: the empty string is sent to
itself; $\mathrm{false} :: l$ to $\mathrm{true} :: \mathrm{dec}(l)$; the string $[\mathrm{true}]$
to the empty string; and $\mathrm{true} :: l$ with $l$ nonempty to $\mathrm{false} :: l$. -/
def dec : List Bool → List Bool
  | [] => []
  | false :: l => true :: dec l
  | [true] => []
  | true :: l => false :: l

/-- **States of the counting scan.** The states of the symbol transducer `stepA`; their arguments
are the bits that the transducer has read and still needs. -/
inductive QA
  | a0
  | dn
  | p (fl : Bool)
  | cp
  | ms (z : Bool)
  | mm (z : Bool)
  | cy (z : Bool)
  | xs
  | tail
  deriving DecidableEq, Fintype

/-- **Transitions of the counting scan.** The transition function of a symbol transducer reading
the symbol form of a verifier state. In `a0` a separator moves to `tail`, emitting it; otherwise
the first component is rewritten bit by bit to its image under `dec`: each leading `false` is
emitted as `true` (`dn`), the first `true` is held back (`p fl`, with `fl` recording whether a
`false` came before it) and emitted as `false` before the next bit (`cp` then copies), and is
dropped if the component ends there. The separator ending the first component is copied and
records $z$, true exactly when that component was $[\mathrm{true}]$; the second and third
components are copied (`ms z`, `mm z`); the separator ending the fourth component (`cy z`) is
preceded by `some z`, and that ending the fifth (`xs`) by `some false`; `tail` copies every
symbol. -/
def stepA : QA → Option Bool → QA × List (Option Bool)
  | .a0, some false => (.dn, [some true])
  | .a0, some true => (.p false, [])
  | .a0, none => (.tail, [none])
  | .dn, some false => (.dn, [some true])
  | .dn, some true => (.p true, [])
  | .dn, none => (.ms false, [none])
  | .p _, some b => (.cp, [some false, some b])
  | .p fl, none => (.ms !fl, [none])
  | .cp, some b => (.cp, [some b])
  | .cp, none => (.ms false, [none])
  | .ms z, some b => (.ms z, [some b])
  | .ms z, none => (.mm z, [none])
  | .mm z, some b => (.mm z, [some b])
  | .mm z, none => (.cy z, [none])
  | .cy z, some b => (.cy z, [some b])
  | .cy z, none => (.xs, [some z, none])
  | .xs, some b => (.xs, [some b])
  | .xs, none => (.tail, [some false, none])
  | .tail, s => (.tail, [s])

/-- **Potential of the counting scan.** $6$ on the states `p fl`, $2$ on `xs`, $0$ on `tail` and
$4$ on every other state. -/
def potA : QA → ℕ
  | .p _ => 6
  | .xs => 2
  | .tail => 0
  | _ => 4

/-- Every transition of the counting scan satisfies the potential inequality of `lift_length_le`
for `potA`. -/
theorem stepA_bound (q : QA) (s : Option Bool) :
    (enc (stepA q s).2).length + potA (stepA q s).1 ≤ rl s + potA q := by
  cases q <;> rcases s with _ | _ | _ <;> simp [stepA, potA, rl]

/-- **One unit of loop A.** On a verifier state whose counter `c` is empty, the identity.
Otherwise the counter becomes $\mathrm{dec}(c)$, the bit "$\mathrm{dec}(c)$ is empty" is appended
to `Y` and $\mathrm{false}$ is appended to `X`. -/
def absA (st : St) : St :=
  if st.c = [] then st else
    { st with c := dec st.c, Y := st.Y ++ [decide (dec st.c = [])], X := st.X ++ [false] }

section
variable (l : List Bool) (r : List (Option Bool))
@[simp] theorem soA_cp : sout stepA .cp (l.map some ++ none :: r) =
    l.map some ++ none :: sout stepA (.ms false) r := by
  simp [(sout_block (step := stepA) (q := QA.cp) (fun _ => rfl) l r).1, stepA]
@[simp] theorem sfA_cp : sfin stepA .cp (l.map some ++ none :: r) = sfin stepA (.ms false) r :=
  (sout_block (q := QA.cp) (fun _ => rfl) l r).2
@[simp] theorem soA_ms (z : Bool) : sout stepA (.ms z) (l.map some ++ none :: r) =
    l.map some ++ none :: sout stepA (.mm z) r := by
  simp [(sout_block (step := stepA) (q := QA.ms z) (fun _ => rfl) l r).1, stepA]
@[simp] theorem sfA_ms (z : Bool) :
    sfin stepA (.ms z) (l.map some ++ none :: r) = sfin stepA (.mm z) r :=
  (sout_block (q := QA.ms z) (fun _ => rfl) l r).2
@[simp] theorem soA_mm (z : Bool) : sout stepA (.mm z) (l.map some ++ none :: r) =
    l.map some ++ none :: sout stepA (.cy z) r := by
  simp [(sout_block (step := stepA) (q := QA.mm z) (fun _ => rfl) l r).1, stepA]
@[simp] theorem sfA_mm (z : Bool) :
    sfin stepA (.mm z) (l.map some ++ none :: r) = sfin stepA (.cy z) r :=
  (sout_block (q := QA.mm z) (fun _ => rfl) l r).2
@[simp] theorem soA_cy (z : Bool) : sout stepA (.cy z) (l.map some ++ none :: r) =
    l.map some ++ some z :: none :: sout stepA .xs r := by
  simp [(sout_block (step := stepA) (q := QA.cy z) (fun _ => rfl) l r).1, stepA]
@[simp] theorem sfA_cy (z : Bool) :
    sfin stepA (.cy z) (l.map some ++ none :: r) = sfin stepA .xs r :=
  (sout_block (q := QA.cy z) (fun _ => rfl) l r).2
@[simp] theorem soA_xs : sout stepA .xs (l.map some ++ none :: r) =
    l.map some ++ some false :: none :: sout stepA .tail r := by
  simp [(sout_block (step := stepA) (q := QA.xs) (fun _ => rfl) l r).1, stepA]
@[simp] theorem sfA_xs : sfin stepA .xs (l.map some ++ none :: r) = sfin stepA .tail r :=
  (sout_block (q := QA.xs) (fun _ => rfl) l r).2
end

theorem tailA_copy (l : List (Option Bool)) :
    sout stepA .tail l = l ∧ sfin stepA .tail l = .tail :=
  sout_all (fun s => by cases s <;> rfl) l

/-- From `dn`, the counting scan rewrites a first component $c$ to $\mathrm{dec}(c)$, keeps its
separator and continues in `ms false`. -/
theorem soA_dn (c : List Bool) (r : List (Option Bool)) :
    sout stepA .dn (c.map some ++ none :: r) =
      (dec c).map some ++ none :: sout stepA (.ms false) r ∧
    sfin stepA .dn (c.map some ++ none :: r) = sfin stepA (.ms false) r := by
  induction c with
  | nil => simp [stepA, dec]
  | cons b c ih =>
    cases b with
    | false => simp [stepA, dec, ih]
    | true =>
      cases c with
      | nil => simp [stepA, dec]
      | cons b' c => simp [stepA, dec]

/-- From `a0`, the counting scan rewrites a nonempty first component $c$ to $\mathrm{dec}(c)$,
keeps its separator and continues in `ms z`, where $z$ says whether $\mathrm{dec}(c)$ is empty. -/
theorem soA_a0 (c : List Bool) (hc : c ≠ []) (r : List (Option Bool)) :
    sout stepA .a0 (c.map some ++ none :: r) =
      (dec c).map some ++ none :: sout stepA (.ms (decide (dec c = []))) r ∧
    sfin stepA .a0 (c.map some ++ none :: r) = sfin stepA (.ms (decide (dec c = []))) r := by
  match c, hc with
  | false :: c, _ => simp [stepA, dec, soA_dn]
  | [true], _ => simp [stepA, dec]
  | true :: b :: c, _ => simp [stepA, dec]

/-- From `a0`, the counting scan outputs on the symbol form of a verifier state the symbol form of
its image under `absA`, and ends in `tail`. -/
theorem sout_stepA (st : St) :
    sout stepA .a0 (encC [st.c, st.E, st.M, st.Y, st.X, [st.ok, st.seen]]) =
      encC [(absA st).c, (absA st).E, (absA st).M, (absA st).Y, (absA st).X,
        [(absA st).ok, (absA st).seen]] ∧
    sfin stepA .a0 (encC [st.c, st.E, st.M, st.Y, st.X, [st.ok, st.seen]]) = .tail := by
  obtain ⟨c, E, M, Y, X, ok, seen⟩ := st
  by_cases hc : c = []
  · subst hc
    simp [stepA, absA, (tailA_copy _).1, (tailA_copy _).2]
  · simp only [encC_cons, encC_nil]
    rw [(soA_a0 c hc _).1, (soA_a0 c hc _).2]
    simp [absA, hc, (tailA_copy _).1, (tailA_copy _).2]

/-- **The raw counting step.** The raw scan of the counting scan `stepA` from `a0`, with empty
final output. -/
def rawA : List Bool → List Bool := lift stepA (fun _ => []) .a0

/-- On the raw form of a verifier state, the raw counting step computes the raw form of its image
under `absA`. -/
theorem rawA_encode (st : St) : rawA (encode st) = encode (absA st) := by
  rw [rawA, encode, lift_enc, (sout_stepA st).1, encode, List.append_nil]

/-- The raw counting step lengthens a bit string by at most $4$ bits. -/
theorem rawA_length_le (x : List Bool) : (rawA x).length ≤ x.length + 4 := by
  simpa [rawA, potA] using
    lift_length_le stepA (fun _ => []) potA 0 stepA_bound (fun _ => by simp) .a0 x

/-! ### The initial scan -/

/-- **States of the initial scan.** The states of the symbol transducer `step1`. -/
inductive Q1
  | n0 (last : Option Bool)
  | n1 (last : Option Bool)
  | g0 | g1 | g2
  | w
  | tail
  | junk
  deriving DecidableEq, Fintype

/-- **Completion bit of a numeral.** $[\mathrm{true}]$ for `some false`, and the empty string
for `some true` and for `none`. -/
def fix : Option Bool → List Bool
  | some false => [true]
  | _ => []

/-- **Transitions of the initial scan.** The transition function of a symbol transducer reading
the bit symbols of a raw string $x$, a separator, the bit symbols of a certificate and a
separator. It reads the bits of $x$ in pairs `true, b` (emitting `some b`, state `n1` then `n0`)
until a bit `false`, which emits the symbols of `fix l`, with `l` the last bit emitted, and a
separator. It then reads entry blocks: `false` emits `some false`, the bits `true, true, false`
emit `some true`, and a separator emits a separator. The certificate bits are copied, and the
separator after them is emitted followed by the symbols `none, none, none, some true, some false,
none`. Every other input leads to `junk`; `junk` and `tail` emit nothing. -/
def step1 : Q1 → Option Bool → Q1 × List (Option Bool)
  | .n0 l, some true => (.n1 l, [])
  | .n0 l, some false => (.g0, (fix l).map some ++ [none])
  | .n0 _, none => (.junk, [])
  | .n1 _, some b => (.n0 (some b), [some b])
  | .n1 _, none => (.junk, [])
  | .g0, some false => (.g0, [some false])
  | .g0, some true => (.g1, [])
  | .g0, none => (.w, [none])
  | .g1, some true => (.g2, [])
  | .g1, _ => (.junk, [])
  | .g2, some false => (.g0, [some true])
  | .g2, _ => (.junk, [])
  | .w, some b => (.w, [some b])
  | .w, none => (.tail, [none, none, none, some true, some false, none])
  | .tail, _ => (.tail, [])
  | .junk, _ => (.junk, [])

/-- **Canonical form of a numeral payload.** A bit string followed by `true` if its last bit is
`false`, and unchanged otherwise. -/
def canon (nb : List Bool) : List Bool :=
  nb ++ fix nb.getLast?

/-- From `n0 l`, the initial scan reads the bits of a self-delimited block of `nb`, emits `nb`
followed by `fix` of its last bit (or of `l` if `nb` is empty) and a separator, and continues in
`g0`. -/
theorem so1_n0 (nb : List Bool) (l : Option Bool) (r : List (Option Bool)) :
    sout step1 (.n0 l) ((MetaMathlibExt.BitstringEncoding.delimit nb).map some ++ r) =
      nb.map some ++ (fix (nb.getLast?.or l)).map some ++ none :: sout step1 .g0 r ∧
    sfin step1 (.n0 l) ((MetaMathlibExt.BitstringEncoding.delimit nb).map some ++ r) =
      sfin step1 .g0 r := by
  induction nb generalizing l with
  | nil => simp [MetaMathlibExt.BitstringEncoding.delimit, step1]
  | cons b nb ih =>
    have := ih (some b)
    simp only [MetaMathlibExt.BitstringEncoding.delimit, List.map_cons, List.cons_append,
      sout_cons, sfin_cons, step1] at this ⊢
    refine ⟨?_, this.2⟩
    rw [this.1]
    cases nb with
    | nil => simp
    | cons a nb =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (show (a :: nb).getLast?.isSome by simp)
      simp [hd]

open MetaMathlibExt.BitstringEncoding in
/-- From `g0`, the initial scan reads the self-delimited blocks of a list of payloads `[]` or
`[true]` and emits one bit symbol per payload, `false` for `[]` and `true` for `[true]`. -/
theorem so1_g0 (bs : List (List Bool)) (hbs : ∀ b ∈ bs, b = [] ∨ b = [true])
    (r : List (Option Bool)) :
    sout step1 .g0 ((bs.map delimit).flatten.map some ++ r) =
      (bs.map fun b => some !b.isEmpty) ++ sout step1 .g0 r ∧
    sfin step1 .g0 ((bs.map delimit).flatten.map some ++ r) = sfin step1 .g0 r := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have ih := ih (fun b hb => hbs b (by simp [hb]))
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.append_assoc]
    rcases hbs b (by simp) with rfl | rfl <;>
      simp only [delimit, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        sout_cons, sfin_cons, step1, ih.1, ih.2] <;> simp

open MetaMathlibExt.BitstringEncoding in
/-- The raw form of the bit symbols of $l$ followed by a separator is the self-delimited form of
$l$. -/
theorem enc_delimit (l : List Bool) : enc (l.map some ++ [none]) = delimit l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ← ih]

/-- **The raw initial scan.** The raw scan of the initial scan `step1` from `n0 none`, with empty
final output. -/
def raw1 : List Bool → List Bool := lift step1 (fun _ => []) (.n0 none)

open MetaMathlibExt.BitstringEncoding in
/-- On the self-delimited form of a matrix input $x$ (a self-delimited block `nb` followed by
self-delimited blocks, each `[]` or `[true]`) followed by the self-delimited form of a
certificate $w$, the raw initial scan computes the raw form of the verifier state with counter
`canon nb`, entry bits one per block (`true` for `[true]`), certificate $w$, empty `Y` and `X`,
`ok` true and `seen` false. -/
theorem raw1_delimit (nb : List Bool) (bs : List (List Bool))
    (hbs : ∀ b ∈ bs, b = [] ∨ b = [true]) (w : List Bool) :
    raw1 (delimit (delimit nb ++ (bs.map delimit).flatten) ++ delimit w) =
      encode ⟨canon nb, bs.map (fun b => !b.isEmpty), w, [], [], true, false⟩ := by
  have he : delimit (delimit nb ++ (bs.map delimit).flatten) ++ delimit w =
      enc (encC [delimit nb ++ (bs.map delimit).flatten, w]) := by
    have : encC [delimit nb ++ (bs.map delimit).flatten, w] =
        ((delimit nb ++ (bs.map delimit).flatten).map some ++ [none]) ++ (w.map some ++ [none]) :=
      by simp
    rw [this, enc_append, enc_delimit, enc_delimit]
  rw [he, raw1, lift_enc, List.append_nil, encode]
  congr 1
  simp only [encC_cons, encC_nil, List.map_append, List.append_assoc]
  rw [(so1_n0 _ _ _).1, (so1_g0 bs hbs _).1]
  have hw := (sout_block (step := step1) (q := .w) (fun _ => rfl) w []).1
  simp only [step1, sout_nil, List.append_nil] at hw
  simp [canon, step1, hw]

/-! ### The final check -/

/-- **States of the final check.** The states of the symbol transducer `stepF`. -/
inductive QF
  | k0 | k1 | k2
  | k3 (lc : Option Bool)
  | k4 | k5
  | k6 (ok : Bool)
  | rej
  deriving DecidableEq, Fintype

/-- **Transitions of the final check.** The transition function of a symbol transducer with no
output. From `k0` and `k1` a separator moves to the next state; in `k2` bits `false` are read and a
separator moves to `k3 none`; `k3` records the last bit read, and a separator moves to `k4` unless
that bit is `false`; in `k4` bits `true` are read and a separator moves to `k5`; in `k5` a bit $b$
moves to `k6 b`, which reads every symbol. Every other transition moves to `rej`. -/
def stepF : QF → Option Bool → QF × List (Option Bool)
  | .k0, none => (.k1, [])
  | .k1, none => (.k2, [])
  | .k2, some false => (.k2, [])
  | .k2, none => (.k3 none, [])
  | .k3 _, some b => (.k3 (some b), [])
  | .k3 lc, none => (if lc = some false then .rej else .k4, [])
  | .k4, some true => (.k4, [])
  | .k4, none => (.k5, [])
  | .k5, some ok => (.k6 ok, [])
  | .k6 ok, _ => (.k6 ok, [])
  | _, _ => (.rej, [])

/-- **Verdict of the final check.** The one-bit string that is `true` exactly in the state
`k6 true`. -/
def finF (q : QF) : List Bool := [decide (q = .k6 true)]

/-- **The raw final check.** The raw scan of the final check `stepF` from `k0`, with final output
`finF`. -/
def rawF : List Bool → List Bool := lift stepF finF .k0

/-- **Acceptance of a verifier state.** A verifier state is accepted when `c` and `E` are empty,
`M` has no `true`, the last bit of `Y` (if any) is not `false`, `X` has no `false`, and `ok` is
true. -/
def accept (st : St) : Bool :=
  decide (st.c = [] ∧ st.E = [] ∧ true ∉ st.M ∧ st.Y.getLast? ≠ some false ∧ false ∉ st.X ∧
    st.ok = true)

theorem sF_out (q : QF) (l : List (Option Bool)) : sout stepF q l = [] := by
  induction l generalizing q with
  | nil => rfl
  | cons s l ih => cases q <;> cases s <;> simp [stepF, ih] <;> split <;> simp

theorem sF_rej (l : List (Option Bool)) : sfin stepF .rej l = .rej := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [stepF] using ih

theorem sF_k6 (ok : Bool) (l : List (Option Bool)) : sfin stepF (.k6 ok) l = .k6 ok := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [stepF] using ih

theorem sF_k2 (M : List Bool) (r : List (Option Bool)) :
    sfin stepF .k2 (M.map some ++ r) = if true ∈ M then .rej else sfin stepF .k2 r := by
  induction M with
  | nil => simp
  | cons b M ih => cases b <;> simp [stepF, ih, sF_rej]

theorem sF_k3 (Y : List Bool) (lc : Option Bool) (r : List (Option Bool)) :
    sfin stepF (.k3 lc) (Y.map some ++ r) = sfin stepF (.k3 (Y.getLast?.or lc)) r := by
  induction Y generalizing lc with
  | nil => simp
  | cons b Y ih =>
    simp only [List.map_cons, List.cons_append, sfin_cons, stepF, ih]
    cases Y with
    | nil => simp
    | cons a Y =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (show (a :: Y).getLast?.isSome by simp)
      simp [hd]

theorem sF_k4 (X : List Bool) (r : List (Option Bool)) :
    sfin stepF .k4 (X.map some ++ r) = if false ∈ X then .rej else sfin stepF .k4 r := by
  induction X with
  | nil => simp
  | cons b X ih => cases b <;> simp [stepF, ih, sF_rej]

theorem sF_start (l : List Bool) (r : List (Option Bool)) (q : QF) (hq : q = .k0 ∨ q = .k1) :
    sfin stepF q (l.map some ++ r) = if l = [] then sfin stepF q r else .rej := by
  cases l with
  | nil => simp
  | cons b l => rcases hq with rfl | rfl <;> simp [stepF, sF_rej]

theorem sfin_stepF (st : St) :
    sfin stepF .k0 (encC [st.c, st.E, st.M, st.Y, st.X, [st.ok, st.seen]]) =
      if st.c = [] ∧ st.E = [] ∧ true ∉ st.M ∧ st.Y.getLast? ≠ some false ∧ false ∉ st.X then
        .k6 st.ok else .rej := by
  obtain ⟨c, E, M, Y, X, ok, seen⟩ := st
  simp only [encC_cons, encC_nil]
  rw [sF_start c _ .k0 (.inl rfl)]
  by_cases hc : c = []
  · simp only [hc, ite_true, sfin_cons, stepF]
    rw [sF_start E _ .k1 (.inr rfl)]
    by_cases hE : E = []
    · simp only [hE, ite_true, sfin_cons, stepF]
      rw [sF_k2]
      by_cases hM : true ∈ M
      · simp [hM]
      · simp only [hM, ite_false, sfin_cons, stepF]
        rw [sF_k3]
        simp only [sfin_cons, Option.or_none, stepF]
        by_cases hY : Y.getLast? = some false
        · simp [hY, sF_rej]
        · simp only [hY, ite_false]
          rw [sF_k4]
          by_cases hX : false ∈ X
          · simp [hX]
          · simp [hX, hY, stepF]
    · simp [hE]
  · simp [hc]

/-- On the raw form of a verifier state, the raw final check outputs the one-bit string of its
acceptance. -/
theorem rawF_encode (st : St) : rawF (encode st) = [accept st] := by
  rw [rawF, encode, lift_enc, sF_out, enc_nil, List.nil_append, finF, sfin_stepF, accept]
  split <;> simp_all

/-- The raw final check outputs exactly one bit on every bit string. -/
theorem rawF_length (x : List Bool) : (rawF x).length = 1 := by
  have hout (q : QF) (s : Option Bool) : (stepF q s).2 = [] := by
    simpa using sF_out q [s]
  suffices ∀ p : QF × Bool, (scan (rstep stepF) (fun p => finF p.1) p x).length = 1 from this _
  induction x with
  | nil => intro p; rfl
  | cons b x ih =>
    rintro ⟨q, f⟩
    cases f <;> cases b <;> simp [scan, rstep, hout, ih]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership
