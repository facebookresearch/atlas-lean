/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.BasicPadding
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
public import CSLibExt.Computability.Complexity.BoolClosure
public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Polynomial-time pieces of padded verifiers

The padded verifier of `CSLibExt.Complexity.InteractiveProofs.BasicPadding` reads, from an
encoded triple `(x, c, t)` of an input, a coin string and a transcript, the first `ρ x` rounds of
`t`, checks their lengths against `κ x`, and truncates `c` to `σ x` coins. This file shows that
these operations are polynomial-time for the canonical bitstring encodings, from three existing
closure tools: finite-state scans (`StreamScan.polyScan`), bounded iteration
(`IsPolyTime.iterate`) and raw-encoding transfer (`StreamScan.polyEncoded`,
`PHCollapse.polyFromRaw`, `PHCollapse.polyDecode`).

* `isPolyTime_pair`, `isPolyTime_prod_fst`, `isPolyTime_prod_snd`, `isPolyTime_ite_nil`,
  `isPolyTime_take_replicate`: small closure lemmas.
* `ipFrames`: one bounded iteration that walks the frames of an encoded list of bit strings,
  keeping the first `|u|` entries and checking that each has length at most `|k|`
  (`ipFrames_encode`, `isPolyTime_ipFrames`).
* `isPolyTime_map_fst_any`: a polynomial-time map applied to the first component of a pair
  with an arbitrary second component.
* `isPolyTime_padMsg`, `isPolyTime_padDec`: the padded verifier functions are polynomial-time
  when the verifier is and the per-input numbers of rounds, coins and the cap are computable
  in unary in polynomial time.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Canonical encodings -/

theorem encode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

theorem encode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

theorem encode_nil {α : Type} [BitstringEncoding α] : bitEncode ([] : List α) = [] := rfl

theorem encode_bool (b : Bool) : bitEncode b = [b] := rfl

theorem encode_bits_cons (b : Bool) (x : List Bool) :
    bitEncode (b :: x) = true :: b :: false :: bitEncode x := rfl

theorem encode_append_singleton {α : Type} [BitstringEncoding α] (l : List α) (a : α) :
    bitEncode (l ++ [a]) = bitEncode l ++ delimit (bitEncode a) := by
  induction l with
  | nil => simp [encode_cons, encode_nil]
  | cons b l ih => rw [List.cons_append, encode_cons, encode_cons, ih, List.append_assoc]

theorem length_encode_bits (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [encode_bits_cons]
    simp only [List.length_cons, ih]
    omega

theorem length_le_encode_list {α : Type} [BitstringEncoding α] (l : List α) :
    l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encode_cons, List.length_append, length_delimit, List.length_cons]
    omega

theorem head?_getD_encode_bits (x : List Bool) :
    (bitEncode x).head?.getD false = !x.isEmpty := by
  cases x <;> rfl

theorem isEmpty_delimit (p : List Bool) : (delimit p).isEmpty = false := by
  cases p <;> rfl

theorem encode_replicate_false (n : ℕ) :
    bitEncode (List.replicate n false) = (List.replicate n [true, false, false]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encode_bits_cons, ih]

/-! ### Small closure lemmas -/

theorem isPolyTime_of_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  rwa [show g = f from (funext h).symm]

theorem isPolyTime_id : IsPolyTime (fun s : List Bool => s) := polyDecode polyEncode

/-- Two polynomial-time maps on bit strings give a polynomial-time map into pairs. -/
theorem isPolyTime_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : List Bool → α} {g : List Bool → β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (f s, g s)) := by
  apply polyDecode
  change IsPolyTime (fun s => delimit (bitEncode (f s)) ++ bitEncode (g s))
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)

theorem isPolyTime_const {α : Type} [BitstringEncoding α] (c : α) :
    IsPolyTime (fun _ : List Bool => c) :=
  polyDecode (polyConst (bitEncode c))

theorem isPolyTime_prod_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) :=
  polyEncoded (polyField true false) (fun p => by
    rcases p with ⟨a, b⟩
    simp [encode_prod, field_delimit])

theorem isPolyTime_prod_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) :=
  polyEncoded (polyField false true) (fun p => by
    rcases p with ⟨a, b⟩
    simp [encode_prod, field_delimit])

theorem isPolyTime_headD : IsPolyTime (fun s : List Bool => s.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

theorem isPolyTime_not {p : List Bool → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => !p s) :=
  IsPolyTime.combine (fun a _ => !a) hp hp

theorem isPolyTime_length_le {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => decide ((a s).length ≤ (b s).length)) :=
  (isPolyTime_pair hb ha).comp polyLengthLe

theorem isPolyTime_unframeBits : IsPolyTime unframeBits := polyBlocks _ _ _

/-- **Unary length of a list of bit strings.** -/
theorem isPolyTime_replicate_length :
    IsPolyTime (fun t : List (List Bool) => List.replicate t.length false) := by
  have hm : IsPolyTime (marks [true, false, false]) := polyBlocks _ _ _
  refine polyEncoded hm (fun t => ?_)
  have ht : bitEncode t = ((t.map bitEncode).map delimit).flatten := rfl
  rw [ht, marks_frames, encode_replicate_false, List.length_map]

theorem zipWith_xor_replicate_false (l : List Bool) (n : ℕ) :
    List.zipWith xor l (List.replicate n false) = l.take n := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    cases n with
    | zero => simp
    | succ n => simp [List.replicate_succ, ih]

/-- Truncating a bit string to a length given in unary is polynomial-time. -/
theorem isPolyTime_take_replicate {c : List Bool → List Bool} {n : List Bool → ℕ}
    (hc : IsPolyTime c) (hn : IsPolyTime (fun s => List.replicate (n s) false)) :
    IsPolyTime (fun s => (c s).take (n s)) :=
  isPolyTime_of_eq ((isPolyTime_pair hc hn).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor)
    (fun s => zipWith_xor_replicate_false (c s) (n s))

/-! ### Finite-state scans -/

/-- **One step of splitting off the first frame.** The state is `some false` before a marker
bit of the first frame, `some true` before a payload bit of it, and `none` after the first
frame. On a marker bit $b$ the next state is `some true` if $b$ is true and `none` otherwise,
with no output; a payload bit $b$ is output if `left` holds and leads to `some false`; after the
first frame a bit $b$ is output if `right` holds. -/
def ipSplitStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

/-- **Fields of a framed bit string.** `ipField left right w` is the output of the scan of $w$
by `ipSplitStep left right` from the state `some false`: on
$w = \mathrm{delimit}(p) \mathbin{+\!\!+} r$ it is $p$ (if `left`) followed by $r$
(if `right`). -/
def ipField (left right : Bool) : List Bool → List Bool :=
  scan (ipSplitStep left right) (fun _ => []) (some false)

theorem isPolyTime_ipField (left right : Bool) : IsPolyTime (ipField left right) :=
  polyScan _ _ _

@[simp] theorem ipField_nil (left right : Bool) : ipField left right [] = [] := rfl

theorem ipField_delimit (left right : Bool) (p r : List Bool) :
    ipField left right (delimit p ++ r) =
      (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (ipSplitStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, ipSplitStep]
  induction p with
  | nil => simpa [ipField, delimit, scan, ipSplitStep] using tail
  | cons b p ih =>
    cases left <;> simp_all [ipField, delimit, scan, ipSplitStep]

theorem ipField_tail (x : List Bool) : ipField false true (bitEncode x) = bitEncode x.tail := by
  cases x with
  | nil => rfl
  | cons b x =>
    rw [encode_cons, ipField_delimit]
    simp

/-- The slack of the length bound of `ipField_length_aux`: one in the state `some true`. -/
def ipSplitSlack : Option Bool → ℕ
  | none => 0
  | some false => 0
  | some true => 1

theorem ipField_length_aux (w : List Bool) : ∀ q : Option Bool,
    2 * (scan (ipSplitStep true false) (fun _ => []) q w).length +
      (scan (ipSplitStep false true) (fun _ => []) q w).length ≤ w.length + ipSplitSlack q := by
  induction w with
  | nil => intro q; simp [scan]
  | cons b w ih =>
    intro q
    have h0 := ih none
    have h1 := ih (some false)
    have h2 := ih (some true)
    simp only [ipSplitSlack] at h0 h1 h2
    rcases q with _ | ⟨_ | _⟩ <;> cases b <;> simp [scan, ipSplitStep, ipSplitSlack] <;> omega

/-- The payload of the first frame and the rest after it are, together, at most as long as the
input, with the payload counted twice. -/
theorem ipField_length (w : List Bool) :
    2 * (ipField true false w).length + (ipField false true w).length ≤ w.length := by
  simpa [ipField, ipSplitSlack] using ipField_length_aux w (some false)

/-- **One step of decoding a bit list.** The canonical encoding of a bit list writes each bit
$b$ as the block $(\mathrm{true}, b, \mathrm{false})$; the state `none`, `some false`,
`some true` is the position $0, 1, 2$ in the current block, and only the bit at position $1$ is
output. -/
def ipDec3Step : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (some false, [])
  | some false, b => (some true, [b])
  | some true, _ => (none, [])

/-- **Decoding a bit list.** `ipDec3 w` is the output of the scan of $w$ by `ipDec3Step` from
the state `none`: the middle bit of each block of three. -/
def ipDec3 : List Bool → List Bool := scan ipDec3Step (fun _ => []) none

theorem isPolyTime_ipDec3 : IsPolyTime ipDec3 := polyScan _ _ _

@[simp] theorem ipDec3_nil : ipDec3 [] = [] := rfl

theorem ipDec3_encode (x : List Bool) : ipDec3 (bitEncode x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [encode_bits_cons]
    simp only [ipDec3, scan, ipDec3Step] at ih ⊢
    simp [ih]

theorem ipDec3_length_aux (w : List Bool) : ∀ q : Option Bool,
    (scan ipDec3Step (fun _ => []) q w).length ≤ w.length := by
  induction w with
  | nil => intro q; simp [scan]
  | cons b w ih =>
    intro q
    have h0 := ih none
    have h1 := ih (some false)
    have h2 := ih (some true)
    rcases q with _ | ⟨_ | _⟩ <;> simp [scan, ipDec3Step] <;> omega

theorem ipDec3_length (w : List Bool) : (ipDec3 w).length ≤ w.length :=
  ipDec3_length_aux w none

/-- **One step of a gate.** The first bit $b$ is read into the state; afterwards every bit is
copied if $b$ is true and dropped otherwise. -/
def ipGateStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some true, b => (some true, [b])
  | some false, _ => (some false, [])

/-- **Gate.** `ipGate (b :: w)` is $w$ if $b$ is true and empty otherwise. -/
def ipGate : List Bool → List Bool := scan ipGateStep (fun _ => []) none

theorem ipGate_cons (b : Bool) (w : List Bool) : ipGate (b :: w) = if b then w else [] := by
  have hT : ∀ w, scan ipGateStep (fun _ => []) (some true) w = w := by
    intro w
    induction w with
    | nil => rfl
    | cons c w ih => simp [scan, ipGateStep, ih]
  have hF : ∀ w, scan ipGateStep (fun _ => []) (some false) w = [] := by
    intro w
    induction w with
    | nil => rfl
    | cons c w ih => simp [scan, ipGateStep, ih]
  cases b <;> simp [ipGate, scan, ipGateStep, hT, hF]

/-- A polynomial-time map guarded by a polynomial-time test, with the empty bit string as the
default value, is polynomial-time. -/
theorem isPolyTime_ite_nil {p : List Bool → Bool} {g : List Bool → List Bool}
    (hp : IsPolyTime p) (hg : IsPolyTime g) :
    IsPolyTime (fun s => if p s then g s else []) := by
  have hG : IsPolyTime ipGate := polyScan _ _ _
  refine isPolyTime_of_eq ((polyAppend (hp.comp isPolyTime_singleton) hg).comp hG)
    (fun s => ?_)
  simp [ipGate_cons]

/-! ### Walking the frames of an encoded transcript -/

/-- **States of the frame walk.** A state $(u, k, w, a, o)$ holds a unary counter $u$ of the
entries still to keep, a unary cap $k$, the rest $w$ of the encoded list, the list $a$ of the
entries kept so far and the flag $o$ recording that every kept entry respects the cap. -/
abbrev FrameState := List Bool × List Bool × List Bool × List (List Bool) × Bool

/-- **Conditional append.** `ipAppendIf c a e` is $a \mathbin{+\!\!+} [e]$ if $c$ is true and
$a$ otherwise. -/
def ipAppendIf (c : Bool) (a : List (List Bool)) (e : List Bool) : List (List Bool) :=
  if c then a ++ [e] else a

theorem encode_ipAppendIf (c : Bool) (a : List (List Bool)) (e : List Bool) :
    bitEncode (ipAppendIf c a e) = bitEncode a ++ (if c then delimit (bitEncode e) else []) := by
  cases c <;> simp [ipAppendIf, encode_append_singleton]

/-- **One step of the frame walk.** From $(u, k, w, a, o)$, let $e$ be the decoded payload of the
first frame of $w$. The next state is $(u', k, w', a', o')$, where $u'$ drops one unit of $u$,
$w'$ is the rest of $w$ after its first frame, $a'$ is $a \mathbin{+\!\!+} [e]$ if both $u$ and
$w$ are nonempty and $a$ otherwise, and $o'$ is $o$ and, if $u$ is nonempty, $|e| \le |k|$. -/
def ipFramesStep : FrameState → FrameState
  | (u, k, w, a, o) =>
    (u.tail, k, ipField false true w,
      ipAppendIf (!u.isEmpty && !w.isEmpty) a (ipDec3 (ipField true false w)),
      o && (u.isEmpty || decide ((ipDec3 (ipField true false w)).length ≤ k.length)))

/-- **The frame walk.** `ipFrames u k w` runs `ipFramesStep` from $(u, k, w, [], \mathrm{true})$
for one more step than the length of the encoding of that state, and returns the kept entries
and the flag. -/
def ipFrames (u k w : List Bool) : List (List Bool) × Bool :=
  (ipFramesStep^[(bitEncode ((u, k, w, [], true) : FrameState)).length + 1]
    (u, k, w, [], true)).2.2.2

/-- Raw view: the encoding of the first component. -/
def frU (s : List Bool) : List Bool := field true false s

/-- Raw view: the encoding of the second component. -/
def frK (s : List Bool) : List Bool := field true false (field false true s)

/-- Raw view: the encoding of the third component. -/
def frW (s : List Bool) : List Bool := field true false (field false true (field false true s))

/-- Raw view: the encoding of the fourth component. -/
def frA (s : List Bool) : List Bool :=
  field true false (field false true (field false true (field false true s)))

/-- Raw view: the fifth component. -/
def frO (s : List Bool) : Bool :=
  (field false true (field false true (field false true (field false true s)))).headD false

/-- Raw view: the decoded payload of the first frame of the third component. -/
def frE (s : List Bool) : List Bool := ipDec3 (ipField true false (unframeBits (frW s)))

/-- **One raw step of the frame walk.** On the encoding of a state it writes the encoding of
the next state (`ipFramesRaw_encode`). -/
def ipFramesRaw (s : List Bool) : List Bool :=
  delimit (ipField false true (frU s)) ++ (delimit (frK s) ++
    (delimit (bitEncode (ipField false true (unframeBits (frW s)))) ++
      (delimit (frA s ++ (if ((frU s).headD false && (frW s).headD false) then
          delimit (bitEncode (frE s)) else [])) ++
        [frO s && (!(frU s).headD false ||
          decide ((frE s).length ≤ (unframeBits (frK s)).length))])))

theorem ipFramesRaw_encode (st : FrameState) :
    ipFramesRaw (bitEncode st) = bitEncode (ipFramesStep st) := by
  rcases st with ⟨u, k, w, a, o⟩
  simp [ipFramesRaw, frU, frK, frW, frA, frO, frE, ipFramesStep, encode_prod, encode_bool,
    field_delimit, unframeBits_encode, ipField_tail, head?_getD_encode_bits, encode_ipAppendIf]

theorem isPolyTime_ipFramesRaw : IsPolyTime ipFramesRaw := by
  have f₁ := polyField false true
  have hU : IsPolyTime frU := polyField true false
  have hK : IsPolyTime frK := f₁.comp (polyField true false)
  have hW : IsPolyTime frW := (f₁.comp f₁).comp (polyField true false)
  have hA : IsPolyTime frA := ((f₁.comp f₁).comp f₁).comp (polyField true false)
  have hO : IsPolyTime frO := (((f₁.comp f₁).comp f₁).comp f₁).comp isPolyTime_headD
  have hW' := hW.comp isPolyTime_unframeBits
  have hE : IsPolyTime frE := (hW'.comp (isPolyTime_ipField true false)).comp isPolyTime_ipDec3
  have hC := IsPolyTime.combine (fun a b => a && b) (hU.comp isPolyTime_headD)
    (hW.comp isPolyTime_headD)
  have p₁ := (hU.comp (isPolyTime_ipField false true)).comp polyDelimit
  have p₂ := hK.comp polyDelimit
  have p₃ := ((hW'.comp (isPolyTime_ipField false true)).comp
    (polyEncode (α := List Bool))).comp polyDelimit
  have p₄ := (polyAppend hA (isPolyTime_ite_nil hC
    ((hE.comp (polyEncode (α := List Bool))).comp polyDelimit))).comp polyDelimit
  have p₅ := (IsPolyTime.combine (fun a b => a && b) hO (IsPolyTime.combine (fun a b => a || b)
    (isPolyTime_not (hU.comp isPolyTime_headD))
    (isPolyTime_length_le hE (hK.comp isPolyTime_unframeBits)))).comp isPolyTime_singleton
  exact isPolyTime_of_eq (polyAppend p₁ (polyAppend p₂ (polyAppend p₃ (polyAppend p₄ p₅))))
    (fun s => rfl)

theorem isPolyTime_ipFramesStep : IsPolyTime ipFramesStep :=
  polyEncoded isPolyTime_ipFramesRaw ipFramesRaw_encode

theorem ipFramesStep_length (st : FrameState) :
    (bitEncode (ipFramesStep st)).length ≤ (bitEncode st).length + 2 := by
  rcases st with ⟨u, k, w, a, o⟩
  have hw := ipField_length w
  have he := ipDec3_length (ipField true false w)
  have hif : ∀ c : Bool, (if c = true then
      delimit (bitEncode (ipDec3 (ipField true false w))) else []).length ≤
        6 * (ipDec3 (ipField true false w)).length + 1 := by
    intro c
    cases c
    · simp
    · simp [length_delimit, length_encode_bits]
      omega
  have hc := hif (!u.isEmpty && !w.isEmpty)
  simp only [ipFramesStep, encode_prod, encode_ipAppendIf, encode_bool, List.length_append,
    length_delimit, length_encode_bits, List.length_singleton, List.length_tail]
  omega

theorem ipFramesStep_iterate_nil (k : List Bool) (a : List (List Bool)) (o : Bool) :
    ∀ (n : ℕ) (u : List Bool), (ipFramesStep^[n] (u, k, [], a, o)).2.2.2 = (a, o) := by
  intro n
  induction n with
  | zero => intro u; rfl
  | succ n ih =>
    intro u
    rw [Function.iterate_succ_apply]
    have hs : ipFramesStep (u, k, [], a, o) = (u.tail, k, [], a, o) := by
      simp [ipFramesStep, ipAppendIf]
    rw [hs, ih]

theorem ipFramesStep_iterate (k : List Bool) (t : List (List Bool)) :
    ∀ (u : List Bool) (a : List (List Bool)) (o : Bool) (n : ℕ), t.length ≤ n →
      (ipFramesStep^[n] (u, k, bitEncode t, a, o)).2.2.2 =
        (a ++ t.take u.length,
          o && (t.take u.length).all fun e => decide (e.length ≤ k.length)) := by
  induction t with
  | nil =>
    intro u a o n _
    rw [encode_nil, ipFramesStep_iterate_nil]
    simp
  | cons e t ih =>
    intro u a o n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Function.iterate_succ_apply]
    have hs : ipFramesStep (u, k, bitEncode (e :: t), a, o) =
        (u.tail, k, bitEncode t, ipAppendIf (!u.isEmpty) a e,
          o && (u.isEmpty || decide (e.length ≤ k.length))) := by
      simp [ipFramesStep, encode_cons, ipField_delimit, ipDec3_encode, isEmpty_delimit]
    have hm : t.length ≤ m := by simp at hn; omega
    rw [hs]
    cases u with
    | nil => simpa [ipAppendIf] using ih [] a o m hm
    | cons b u =>
      simpa [ipAppendIf, List.take_succ_cons, List.all_cons, Bool.and_assoc] using
        ih u (a ++ [e]) (o && decide (e.length ≤ k.length)) m hm

/-- **The frame walk on an encoded list.** On the encoding of a list $t$ of bit strings,
`ipFrames u k` returns the first $|u|$ entries of $t$ and whether each of them has length at
most $|k|$. -/
theorem ipFrames_encode (u k : List Bool) (t : List (List Bool)) :
    ipFrames u k (bitEncode t) =
      (t.take u.length, (t.take u.length).all fun e => decide (e.length ≤ k.length)) := by
  rw [ipFrames, ipFramesStep_iterate k t u [] true]
  · simp
  · have h := length_le_encode_list t
    simp only [encode_prod, List.length_append, length_delimit, length_encode_bits]
    omega

theorem isPolyTime_ipFrames {U K W : List Bool → List Bool} (hU : IsPolyTime U)
    (hK : IsPolyTime K) (hW : IsPolyTime W) :
    IsPolyTime (fun s => ipFrames (U s) (K s) (W s)) := by
  have hinit : IsPolyTime
      (fun s => ((U s, K s, W s, ([] : List (List Bool)), true) : FrameState)) :=
    isPolyTime_pair hU (isPolyTime_pair hK (isPolyTime_pair hW
      (isPolyTime_pair (isPolyTime_const _) (isPolyTime_const _))))
  have hiter := IsPolyTime.iterate isPolyTime_ipFramesStep 2 ipFramesStep_length
  have hproj : IsPolyTime (fun st : FrameState => st.2.2.2) :=
    polyEncoded (((polyField false true).comp (polyField false true)).comp
      (polyField false true)) (fun st => by
        rcases st with ⟨u, k, w, a, o⟩
        simp [encode_prod, field_delimit])
  exact isPolyTime_of_eq ((hinit.comp hiter).comp hproj) (fun s => rfl)

/-! ### Reading an encoded verifier query -/

/-- The input of an encoded query $(x, c, t)$. -/
def qInput (s : List Bool) : List Bool := unframeBits (field true false s)

/-- The coin string of an encoded query $(x, c, t)$. -/
def qCoins (s : List Bool) : List Bool := unframeBits (field true false (field false true s))

/-- The encoding of the transcript of an encoded query $(x, c, t)$. -/
def qTranscriptRaw (s : List Bool) : List Bool := field false true (field false true s)

/-- The transcript of an encoded query $(x, c, t)$, decoded by the frame walk. -/
def qTranscript (s : List Bool) : List (List Bool) :=
  (ipFrames (qTranscriptRaw s) [] (qTranscriptRaw s)).1

theorem qInput_encode (x c : List Bool) (t : List (List Bool)) :
    qInput (bitEncode (x, c, t)) = x := by
  simp [qInput, encode_prod, field_delimit, unframeBits_encode]

theorem qCoins_encode (x c : List Bool) (t : List (List Bool)) :
    qCoins (bitEncode (x, c, t)) = c := by
  simp [qCoins, encode_prod, field_delimit, unframeBits_encode]

theorem qTranscriptRaw_encode (x c : List Bool) (t : List (List Bool)) :
    qTranscriptRaw (bitEncode (x, c, t)) = bitEncode t := by
  simp [qTranscriptRaw, encode_prod, field_delimit]

theorem qTranscript_encode (x c : List Bool) (t : List (List Bool)) :
    qTranscript (bitEncode (x, c, t)) = t := by
  rw [qTranscript, qTranscriptRaw_encode, ipFrames_encode]
  exact List.take_of_length_le (length_le_encode_list t)

theorem isPolyTime_qInput : IsPolyTime qInput :=
  (polyField true false).comp isPolyTime_unframeBits

theorem isPolyTime_qCoins : IsPolyTime qCoins :=
  ((polyField false true).comp (polyField true false)).comp isPolyTime_unframeBits

theorem isPolyTime_qTranscriptRaw : IsPolyTime qTranscriptRaw :=
  (polyField false true).comp (polyField false true)

theorem isPolyTime_qTranscript : IsPolyTime qTranscript :=
  (isPolyTime_ipFrames isPolyTime_qTranscriptRaw (isPolyTime_const []) isPolyTime_qTranscriptRaw
    ).comp (isPolyTime_prod_fst (α := List (List Bool)) (β := Bool))

/-! ### Polynomial time of the padded verifier -/

/-- **Mapping the first component.** If $f$ is polynomial-time on bit strings, then
$(x, b) \mapsto (f(x), b)$ is polynomial-time for every encoded type of second components. -/
theorem isPolyTime_map_fst_any {β : Type} [BitstringEncoding β] {f : List Bool → List Bool}
    (hf : IsPolyTime f) : IsPolyTime (fun p : List Bool × β => (f p.1, p.2)) := by
  refine polyEncoded (f := fun s =>
      delimit (bitEncode (f (unframeBits (field true false s)))) ++ field false true s)
    (polyAppend (((((polyField true false).comp isPolyTime_unframeBits).comp hf).comp
      (polyEncode (α := List Bool))).comp polyDelimit) (polyField false true)) (fun p => ?_)
  rcases p with ⟨x, b⟩
  simp [encode_prod, field_delimit, unframeBits_encode]

/-- **The padded message function is polynomial-time.** If $V_{\mathrm{msg}}$ is polynomial-time
and $x \mapsto 0^{\rho(x)}$ and $x \mapsto 0^{\sigma(x)}$ are polynomial-time, then so is
`padMsg Vmsg ρ σ`. -/
theorem isPolyTime_padMsg {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {ρ σ : List Bool → ℕ} (hV : IsPolyTime Vmsg)
    (hρ : IsPolyTime (fun x => List.replicate (ρ x) false))
    (hσ : IsPolyTime (fun x => List.replicate (σ x) false)) :
    IsPolyTime (padMsg Vmsg ρ σ) := by
  have hx := isPolyTime_qInput
  have htest : IsPolyTime (fun s => !decide (2 * ρ (qInput s) ≤ (qTranscript s).length)) := by
    refine isPolyTime_of_eq (isPolyTime_not (isPolyTime_length_le
      (polyAppend (hx.comp hρ) (hx.comp hρ))
      (isPolyTime_qTranscript.comp isPolyTime_replicate_length))) (fun s => ?_)
    simp only [Function.comp_apply, List.length_append, List.length_replicate, two_mul]
  have hcoins : IsPolyTime (fun s => (qCoins s).take (σ (qInput s))) :=
    isPolyTime_take_replicate (n := fun s => σ (qInput s)) isPolyTime_qCoins (hx.comp hσ)
  have hq : IsPolyTime (fun s => Vmsg (qInput s, (qCoins s).take (σ (qInput s)),
      qTranscript s)) :=
    (isPolyTime_pair hx (isPolyTime_pair hcoins isPolyTime_qTranscript)).comp hV
  refine polyFromRaw (isPolyTime_ite_nil htest hq) (fun p => ?_)
  rcases p with ⟨x, c, t⟩
  simp only [qInput_encode, qCoins_encode, qTranscript_encode, padMsg]
  by_cases h : 2 * ρ x ≤ t.length <;> simp [h]

/-- **The padded decision function is polynomial-time.** If $V_{\mathrm{dec}}$ is
polynomial-time and $x \mapsto 0^{\rho(x)}$, $x \mapsto 0^{\sigma(x)}$ and
$x \mapsto 0^{\kappa(x)}$ are polynomial-time, then so is `padDec Vdec ρ σ κ`. -/
theorem isPolyTime_padDec {Vdec : List Bool × List Bool × List (List Bool) → Bool}
    {ρ σ κ : List Bool → ℕ} (hV : IsPolyTime Vdec)
    (hρ : IsPolyTime (fun x => List.replicate (ρ x) false))
    (hσ : IsPolyTime (fun x => List.replicate (σ x) false))
    (hκ : IsPolyTime (fun x => List.replicate (κ x) false)) :
    IsPolyTime (padDec Vdec ρ σ κ) := by
  have hx := isPolyTime_qInput
  have hR := isPolyTime_ipFrames (polyAppend (hx.comp hρ) (hx.comp hρ)) (hx.comp hκ)
    isPolyTime_qTranscriptRaw
  have hR₁ := hR.comp (isPolyTime_prod_fst (α := List (List Bool)) (β := Bool))
  have hR₂ := hR.comp (isPolyTime_prod_snd (α := List (List Bool)) (β := Bool))
  have hcoins : IsPolyTime (fun s => (qCoins s).take (σ (qInput s))) :=
    isPolyTime_take_replicate (n := fun s => σ (qInput s)) isPolyTime_qCoins (hx.comp hσ)
  have hq := (isPolyTime_pair hx (isPolyTime_pair hcoins hR₁)).comp hV
  refine polyFromRaw (IsPolyTime.combine (fun a b => a && b) hR₂ hq) (fun p => ?_)
  rcases p with ⟨x, c, t⟩
  simp only [Function.comp_apply, qInput_encode, qCoins_encode, qTranscriptRaw_encode,
    ipFrames_encode, List.length_append, List.length_replicate, padDec, two_mul]

end Cslib.Complexity.InteractiveProofs
