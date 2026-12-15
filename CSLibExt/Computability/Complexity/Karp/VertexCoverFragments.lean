/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Host
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.TuringMachine.Program
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-!
# Fragment matrices of vertex-cover instances, computed in polynomial time

A graph instance `1^k 0 1^n 0 b` of `CSLibExt.Computability.Complexity.Karp.Clique` (`k`
and `n` in unary, then one bit per vertex pair) is sent to an SNP–fragment matrix with one
column per vertex and two rows per edge, in the instance format `(m, rows, K)` of the minimum
error correction problem, together with a list of column weights.

* `fragRow n i j b`: the row of length `n` with entry `0` at `i`, entry `1` (if `b`) or `0` (if
  not) at `j`, and the hole code `2` everywhere else.
* `fragRows n bits`: for each pair `(i, j)` of `pairs n` whose bit is set, the two rows
  `fragRow n i j false` and `fragRow n i j true`, in the order of `pairs n`.
* `fragInstance k n bits`: the instance `((n, fragRows n bits, k), [1, …, 1])` with `n` weights.
* `fragMap`: the map on bit strings sending `1^k 0 1^n 0 b` with `k ≤ n` and one bit per pair
  to the canonical encoding of `fragInstance k n b`, and every other bit string to the empty
  string; `isPolyTime_fragMap` says it is polynomial-time.

The rows need a counter machine, since their total length grows like `n³`. The machine `prog`
reads `k` and `n` in unary, checks `k ≤ n`, walks the pairs of `pairs n` with the gaps of the
current pair on unary counters, consuming one pair bit per pair, and writes the bits of the two
rows of each set pair, inside their frames, to a buffer. It then checks that no pair bit is left
and outputs a validity bit followed by the rows (`walkF`), within `100 (|x| + 1)^3` steps
(`walk_run`). Finite-state passes (`StreamScan.polyScan`) and the unary-to-binary converter
`PolynomialEncoding.UnaryNat` add the frames and numbers around the rows, and drop everything
when the validity bit is false (`fragMap_eq_scan`).
-/

@[expose] public section

namespace Cslib.Complexity.Karp.VertexCoverFragments

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Turing Function
open MetaMathlibExt.TM2Program Cslib.CookLevin

/-- **Fragment row of a vertex pair.** For natural numbers $n$, $i$, $j$ and a bit $b$, the list
of length $n$ whose entry at position $t < n$ is $0$ if $t = i$, otherwise $1$ or $0$ (as $b$ is
true or false) if $t = j$, and $2$ otherwise.

The construction is derived here, for the reduction from VERTEX COVER to minimum weighted SNP
removal. -/
def fragRow (n i j : ℕ) (b : Bool) : List ℕ :=
  (List.range n).map fun t => if t = i then 0 else if t = j then (if b then 1 else 0) else 2

/-- **Fragment rows of a graph.** For a natural number $n$ and a list of pair bits, the rows
`fragRow n i j false` and `fragRow n i j true` for each pair $(i, j)$ of `pairs n` (in that
order) whose matched bit is true.

The construction is derived here, for the reduction from VERTEX COVER to minimum weighted SNP
removal. -/
def fragRows (n : ℕ) (bits : List Bool) : List (List ℕ) :=
  ((pairs n).zip bits).flatMap fun pc =>
    if pc.2 then [fragRow n pc.1.1 pc.1.2 false, fragRow n pc.1.1 pc.1.2 true] else []

/-- **Fragment instance of a graph instance.** For natural numbers $k$, $n$ and pair bits $b$,
the pair of the triple $(n, \mathrm{fragRows}(n, b), k)$ and the list of $n$ weights $1$.

The construction is derived here, for the reduction from VERTEX COVER to minimum weighted SNP
removal. -/
def fragInstance (k n : ℕ) (bits : List Bool) : (ℕ × List (List ℕ) × ℕ) × List ℕ :=
  ((n, fragRows n bits, k), List.replicate n 1)

/-- **Fragment map on bit strings.** A bit string $1^k\,0\,1^n\,0\,b$ (writing $1$ for true and
$0$ for false) with $k \le n$ and one bit of $b$ for each pair $i < j < n$ is sent to the
canonical bitstring encoding of `fragInstance k n b`; every other bit string is sent to the
empty string.

The construction is derived here, for the reduction from VERTEX COVER to minimum weighted SNP
removal. -/
def fragMap (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if k ≤ n ∧ bits.length = (pairs n).length then bitEncode (fragInstance k n bits) else []
  | none => []

/-! ### Delimiting as a homomorphism -/

-- Each bit `b` becomes `true, b`.
@[nolint docBlame]
def dbl (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

@[simp] theorem dbl_nil : dbl [] = [] := rfl

@[simp] theorem dbl_cons (b : Bool) (l : List Bool) : dbl (b :: l) = true :: b :: dbl l := rfl

@[simp] theorem dbl_append (l l' : List Bool) : dbl (l ++ l') = dbl l ++ dbl l' := by
  simp [dbl]

theorem dbl_flatMap {α : Type} (l : List α) (f : α → List Bool) :
    dbl (l.flatMap f) = l.flatMap fun a => dbl (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem delimit_eq_dbl (l : List Bool) : delimit l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]

theorem length_dbl (l : List Bool) : (dbl l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]; omega

/-! ### Output blocks -/

-- The bits of one matrix entry `e` inside its four frames.
@[nolint docBlame]
def blk (e : ℕ) : List Bool :=
  dbl (dbl (dbl (dbl (Computability.encodeNat e)))) ++ dbl (dbl (dbl [false]))

-- The end of one row inside its two outer frames.
@[nolint docBlame]
def rowEnd : List Bool := dbl (dbl [false])

-- The bits of the row `fragRow n i j b` inside its two outer frames, for `i < j < n`.
@[nolint docBlame]
def rowBits (n i j : ℕ) (b : Bool) : List Bool :=
  rep (blk 2) i ++ blk 0 ++ rep (blk 2) (j - i - 1) ++ blk (if b then 1 else 0) ++
    rep (blk 2) (n - 1 - j) ++ rowEnd

-- The bits of the rows of one pair.
@[nolint docBlame]
def pairBits (n : ℕ) (pc : (ℕ × ℕ) × Bool) : List Bool :=
  if pc.2 then rowBits n pc.1.1 pc.1.2 false ++ rowBits n pc.1.1 pc.1.2 true else []

-- The bits of all rows.
@[nolint docBlame]
def rowsOut (n : ℕ) (bits : List Bool) : List Bool := ((pairs n).zip bits).flatMap (pairBits n)

-- What the machine computes: a validity bit, then the rows.
@[nolint docBlame]
def walkF (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if k ≤ n ∧ bits.length = (pairs n).length then true :: rowsOut n bits else [false]
  | none => [false]

/-! ### The machine -/

-- Stacks: input `X`, output `O`, the counters `Kc` (`k`), `N` (`n`), `Rm` (rows left), the gaps
-- `A`, `B`, `C` of the current pair, a scratch `T`, and the reversed output buffer `W`.
@[nolint docBlame]
inductive K | X | O | Kc | N | Rm | A | B | C | T | W
  deriving DecidableEq

instance K.instFintypeEnumFix : Fintype K where
  elems := ⟨↑[K.X, .O, .Kc, .N, .Rm, .A, .B, .C, .T, .W], by decide⟩
  complete := fun x => by cases x <;> decide

-- Labels.
@[nolint docBlame]
inductive Lab
  | rdK | rdN | cmp | rowS | cpB | cpR | pairS
  | gA (r : Bool) | rA (r : Bool) | gB (r : Bool) | rB (r : Bool) | gC (r : Bool) | rC (r : Bool)
  | rowE | fin | mv | fail | done
  deriving DecidableEq

instance Lab.instFintypeEnumFix : Fintype Lab where
  elems := ⟨↑[Lab.rdK, .rdN, .cmp, .rowS, .cpB, .cpR, .pairS, .gA false, .gA true, .rA false,
    .rA true, .gB false, .gB true, .rB false, .rB true, .gC false, .gC true, .rC false, .rC true,
    .rowE, .fin, .mv, .fail, .done], by decide⟩
  complete := fun x => by cases x <;> try decide
                          all_goals (rename_i r; cases r <;> decide)

-- All stacks hold bits.
@[nolint docBlame]
abbrev Γ : K → Type := fun _ => Bool

-- Statements.
@[nolint docBlame]
abbrev Stm := TM2.Stmt Γ Lab Bool

-- Jump.
@[nolint docBlame]
def go (l : Lab) : Stm := .goto fun _ => l

-- Push a bit.
@[nolint docBlame]
def psh (k : K) (b : Bool) (q : Stm) : Stm := .push k (fun _ => b) q

-- Read the top of `k`: `e` if `k` is empty, else pop it and run `t` or `f` by the bit.
@[nolint docBlame]
def rd (k : K) (e t f : Stm) : Stm :=
  .peek k (fun _ o => o.isNone) (.branch id e (.pop k (fun _ o => o.getD false) (.branch id t f)))

-- Pop `k`: `s` if a bit was popped, `e` if `k` was empty.
@[nolint docBlame]
def pp (k : K) (s e : Stm) : Stm := .pop k (fun _ o => o.isSome) (.branch id s e)

-- The machine.
@[nolint docBlame]
def prog : Lab → Stm
  | .rdK => rd .X (go .fail) (psh .Kc true (go .rdK)) (go .rdN)
  | .rdN => rd .X (go .fail) (psh .N true (psh .Rm true (go .rdN))) (go .cmp)
  | .cmp => rd .Kc (go .rowS) (rd .N (go .fail) (go .cmp) (go .cmp)) (go .cmp)
  | .rowS => rd .Rm (go .fin) (go .cpB) (go .cpB)
  | .cpB => pp .Rm (psh .B true (psh .T true (go .cpB))) (go .cpR)
  | .cpR => pp .T (psh .Rm true (go .cpR)) (go .pairS)
  | .pairS => pp .B (rd .X (go .fail) (go (.gA false)) (psh .C true (go .pairS))) (go .rowE)
  | .gA r => pp .A (psh .T true (pushList .W (blk 2) (go (.gA r)))) (go (.rA r))
  | .rA r => pp .T (psh .A true (go (.rA r))) (pushList .W (blk 0) (go (.gB r)))
  | .gB r => pp .B (psh .T true (pushList .W (blk 2) (go (.gB r)))) (go (.rB r))
  | .rB r => pp .T (psh .B true (go (.rB r))) (pushList .W (blk (if r then 1 else 0)) (go (.gC r)))
  | .gC r => pp .C (psh .T true (pushList .W (blk 2) (go (.gC r)))) (go (.rC r))
  | .rC r => pp .T (psh .C true (go (.rC r)))
      (pushList .W rowEnd (if r then psh .C true (go .pairS) else go (.gA true)))
  | .rowE => pp .C (go .rowE) (psh .A true (go .rowS))
  | .fin => rd .X (go .mv) (go .fail) (go .fail)
  | .mv => rd .W (psh .O true (go .done)) (psh .O true (go .mv)) (psh .O false (go .mv))
  | .fail => psh .O false (go .done)
  | .done => .halt

/-! ### Configurations -/

-- The stack contents, field by field.
@[nolint docBlame]
structure Cf where
  x : List Bool
  o : List Bool
  kc : List Bool
  nn : List Bool
  rm : List Bool
  a : List Bool
  b : List Bool
  c : List Bool
  t : List Bool
  w : List Bool

attribute [nolint docBlame] Cf.x Cf.o Cf.kc Cf.nn Cf.rm Cf.a Cf.b Cf.c Cf.t Cf.w

-- The stacks of a record.
@[nolint docBlame]
def Cf.st (s : Cf) : ∀ k : K, List (Γ k)
  | .X => s.x | .O => s.o | .Kc => s.kc | .N => s.nn | .Rm => s.rm | .A => s.a | .B => s.b
  | .C => s.c | .T => s.t | .W => s.w

@[simp] theorem st_X (s : Cf) : s.st .X = s.x := rfl
@[simp] theorem st_O (s : Cf) : s.st .O = s.o := rfl
@[simp] theorem st_Kc (s : Cf) : s.st .Kc = s.kc := rfl
@[simp] theorem st_N (s : Cf) : s.st .N = s.nn := rfl
@[simp] theorem st_Rm (s : Cf) : s.st .Rm = s.rm := rfl
@[simp] theorem st_A (s : Cf) : s.st .A = s.a := rfl
@[simp] theorem st_B (s : Cf) : s.st .B = s.b := rfl
@[simp] theorem st_C (s : Cf) : s.st .C = s.c := rfl
@[simp] theorem st_T (s : Cf) : s.st .T = s.t := rfl
@[simp] theorem st_W (s : Cf) : s.st .W = s.w := rfl

@[simp] theorem up_X (s : Cf) (l : List Bool) : update s.st .X l = { s with x := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_O (s : Cf) (l : List Bool) : update s.st .O l = { s with o := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_Kc (s : Cf) (l : List Bool) : update s.st .Kc l = { s with kc := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_N (s : Cf) (l : List Bool) : update s.st .N l = { s with nn := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_Rm (s : Cf) (l : List Bool) : update s.st .Rm l = { s with rm := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_A (s : Cf) (l : List Bool) : update s.st .A l = { s with a := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_B (s : Cf) (l : List Bool) : update s.st .B l = { s with b := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_C (s : Cf) (l : List Bool) : update s.st .C l = { s with c := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_T (s : Cf) (l : List Bool) : update s.st .T l = { s with t := l }.st := by
  funext k; cases k <;> rfl
@[simp] theorem up_W (s : Cf) (l : List Bool) : update s.st .W l = { s with w := l }.st := by
  funext k; cases k <;> rfl

-- `n` steps lead from label `l` with stacks `s` to label `l'` with stacks `s'`, from any state.
@[nolint docBlame]
def Steps (n : ℕ) (l : Lab) (s : Cf) (l' : Lab) (s' : Cf) : Prop :=
  ∀ v, ∃ v', Run prog n ⟨some l, v, s.st⟩ ⟨some l', v', s'.st⟩

theorem Steps.trans {n m : ℕ} {l l' l'' : Lab} {s s' s'' : Cf} (h₁ : Steps n l s l' s')
    (h₂ : Steps m l' s' l'' s'') : Steps (n + m) l s l'' s'' := fun v => by
  obtain ⟨v', h⟩ := h₁ v
  obtain ⟨v'', h'⟩ := h₂ v'
  exact ⟨v'', h.trans h'⟩

theorem Steps.zero (l : Lab) (s : Cf) : Steps 0 l s l s := fun v => ⟨v, Run.zero _⟩

theorem Steps.of_eq {n m : ℕ} {l l' : Lab} {s s' : Cf} (h : Steps n l s l' s') (hn : n = m) :
    Steps m l s l' s' := hn ▸ h

-- One step, from the statement.
theorem Steps.one {l l' : Lab} {s s' : Cf}
    (h : ∀ v, ∃ v', TM2.stepAux (prog l) v s.st = ⟨some l', v', s'.st⟩) : Steps 1 l s l' s' :=
  fun v => by
    obtain ⟨v', h⟩ := h v
    exact ⟨v', Run.single h⟩

theorem Steps.head {n : ℕ} {l l' l'' : Lab} {s s' s'' : Cf}
    (h : ∀ v, ∃ v', TM2.stepAux (prog l) v s.st = ⟨some l', v', s'.st⟩)
    (h₂ : Steps n l' s' l'' s'') : Steps (1 + n) l s l'' s'' := (Steps.one h).trans h₂

theorem Steps.trans_eq {n : ℕ} {l l' : Lab} {s s' s'' : Cf} (h : Steps n l s l' s')
    (he : s' = s'') : Steps n l s l' s'' := he ▸ h


/-! ### Reading the input -/

-- One machine step on concrete stacks, using the hypotheses in context.
local macro "stp" : tactic =>
  `(tactic| focus
    intro v
    simp [prog, rd, pp, psh, go, TM2.stepAux, stepAux_pushList, List.replicate_succ, *])

theorem rdK_run (r : List Bool) : ∀ (k : ℕ) (s : Cf), s.x = List.replicate k true ++ false :: r →
    Steps (k + 1) .rdK s .rdN { s with x := r, kc := List.replicate k true ++ s.kc }
  | 0, s, hx => Steps.one (by stp)
  | k + 1, s, hx => by
    have h := rdK_run r k { s with x := List.replicate k true ++ false :: r, kc := true :: s.kc }
      rfl
    have h2 := Steps.head (l := .rdK) (s := s) (by stp) h
    refine (h2.of_eq (by omega)).trans_eq ?_
    simp [List.replicate_succ']

theorem rdK_fail : ∀ (k : ℕ) (s : Cf), s.x = List.replicate k true →
    ∃ s', Steps (k + 1) .rdK s .fail s' ∧ s'.o = s.o
  | 0, s, hx => ⟨s, Steps.one (by stp), rfl⟩
  | k + 1, s, hx => by
    obtain ⟨s', h, ho⟩ := rdK_fail k { s with x := List.replicate k true, kc := true :: s.kc } rfl
    exact ⟨s', (Steps.head (l := .rdK) (s := s) (by stp) h).of_eq (by omega), ho⟩

theorem rdN_run (r : List Bool) : ∀ (n : ℕ) (s : Cf), s.x = List.replicate n true ++ false :: r →
    Steps (n + 1) .rdN s .cmp
      { s with x := r, nn := List.replicate n true ++ s.nn, rm := List.replicate n true ++ s.rm }
  | 0, s, hx => Steps.one (by stp)
  | n + 1, s, hx => by
    have h := rdN_run r n { s with
        x := List.replicate n true ++ false :: r, nn := true :: s.nn, rm := true :: s.rm } rfl
    have h2 := Steps.head (l := .rdN) (s := s) (by stp) h
    refine (h2.of_eq (by omega)).trans_eq ?_
    simp [List.replicate_succ']

theorem rdN_fail : ∀ (n : ℕ) (s : Cf), s.x = List.replicate n true →
    ∃ s', Steps (n + 1) .rdN s .fail s' ∧ s'.o = s.o
  | 0, s, hx => ⟨s, Steps.one (by stp), rfl⟩
  | n + 1, s, hx => by
    obtain ⟨s', h, ho⟩ := rdN_fail n { s with
        x := List.replicate n true, nn := true :: s.nn, rm := true :: s.rm } rfl
    exact ⟨s', (Steps.head (l := .rdN) (s := s) (by stp) h).of_eq (by omega), ho⟩

/-! ### Comparing `k` with `n` -/

theorem cmp_ok (n : ℕ) : ∀ (k : ℕ) (s : Cf), s.kc = List.replicate k true →
    s.nn = List.replicate (k + n) true →
    Steps (k + 1) .cmp s .rowS { s with kc := [], nn := List.replicate n true }
  | 0, s, hk, hn => (Steps.one (s' := s) (by stp)).trans_eq (by cases s; simp_all)
  | k + 1, s, hk, hn => by
    have h := cmp_ok n k { s with kc := List.replicate k true, nn := List.replicate (k + n) true }
      rfl rfl
    have hn' : s.nn = true :: List.replicate (k + n) true := by
      rw [hn, show k + 1 + n = (k + n) + 1 by omega, List.replicate_succ]
    have h2 := Steps.head (l := .cmp) (s := s) (by stp) h
    exact (h2.of_eq (by omega)).trans_eq (by simp)

theorem cmp_fail (k : ℕ) : ∀ (n : ℕ) (s : Cf), s.nn = List.replicate n true →
    s.kc = List.replicate (n + k + 1) true → ∃ s', Steps (n + 1) .cmp s .fail s' ∧ s'.o = s.o
  | 0, s, hn, hk => by
    refine ⟨{ s with kc := List.replicate k true }, Steps.one ?_, rfl⟩
    have : s.kc = true :: List.replicate k true := by rw [hk]; simp [List.replicate_succ]
    stp
  | n + 1, s, hn, hk => by
    obtain ⟨s', h, ho⟩ := cmp_fail k n { s with
        nn := List.replicate n true, kc := List.replicate (n + k + 1) true } rfl rfl
    have hk' : s.kc = true :: List.replicate (n + k + 1) true := by
      rw [hk, show n + 1 + k + 1 = (n + k + 1) + 1 by omega, List.replicate_succ]
    clear hk
    exact ⟨s', (Steps.head (l := .cmp) (s := s) (by stp) h).of_eq (by omega), ho⟩

/-! ### Counter loops -/

theorem cpB_run : ∀ (m : ℕ) (s : Cf), s.rm = List.replicate m true →
    Steps (m + 1) .cpB s .cpR { s with
        rm := [], b := List.replicate m true ++ s.b, t := List.replicate m true ++ s.t }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := cpB_run m { s with rm := List.replicate m true, b := true :: s.b, t := true :: s.t }
      rfl
    exact ((Steps.head (l := .cpB) (s := s) (by stp) h1).of_eq (by omega)).trans_eq
      (by simp [List.replicate_succ'])

theorem cpR_run : ∀ (m : ℕ) (s : Cf), s.t = List.replicate m true →
    Steps (m + 1) .cpR s .pairS { s with t := [], rm := List.replicate m true ++ s.rm }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := cpR_run m { s with t := List.replicate m true, rm := true :: s.rm } rfl
    exact ((Steps.head (l := .cpR) (s := s) (by stp) h1).of_eq (by omega)).trans_eq
      (by simp [List.replicate_succ'])

theorem rowE_run : ∀ (m : ℕ) (s : Cf), s.c = List.replicate m true →
    Steps (m + 1) .rowE s .rowS { s with c := [], a := true :: s.a }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := rowE_run m { s with c := List.replicate m true } rfl
    exact ((Steps.head (l := .rowE) (s := s) (by stp) h1).of_eq (by omega)).trans_eq (by simp)

theorem gA_run (r : Bool) : ∀ (m : ℕ) (s : Cf), s.a = List.replicate m true →
    Steps (m + 1) (.gA r) s (.rA r) { s with
        a := [], t := List.replicate m true ++ s.t, w := (rep (blk 2) m).reverse ++ s.w }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := gA_run r m { s with
        a := List.replicate m true, t := true :: s.t, w := (blk 2).reverse ++ s.w } rfl
    exact ((Steps.head (l := .gA r) (s := s) (by stp) h1).of_eq (by omega)).trans_eq
      (by simp [List.replicate_succ', rep_succ])

theorem rA_run (r : Bool) : ∀ (m : ℕ) (s : Cf), s.t = List.replicate m true →
    Steps (m + 1) (.rA r) s (.gB r) { s with
        t := [], a := List.replicate m true ++ s.a, w := (blk 0).reverse ++ s.w }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := rA_run r m { s with t := List.replicate m true, a := true :: s.a } rfl
    exact ((Steps.head (l := .rA r) (s := s) (by stp) h1).of_eq (by omega)).trans_eq
      (by simp [List.replicate_succ'])

theorem gB_run (r : Bool) : ∀ (m : ℕ) (s : Cf), s.b = List.replicate m true →
    Steps (m + 1) (.gB r) s (.rB r) { s with
        b := [], t := List.replicate m true ++ s.t, w := (rep (blk 2) m).reverse ++ s.w }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := gB_run r m { s with
        b := List.replicate m true, t := true :: s.t, w := (blk 2).reverse ++ s.w } rfl
    exact ((Steps.head (l := .gB r) (s := s) (by stp) h1).of_eq (by omega)).trans_eq
      (by simp [List.replicate_succ', rep_succ])

theorem rB_run (r : Bool) : ∀ (m : ℕ) (s : Cf), s.t = List.replicate m true →
    Steps (m + 1) (.rB r) s (.gC r) { s with
        t := [], b := List.replicate m true ++ s.b, w := (blk (if r then 1 else 0)).reverse ++ s.w }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := rB_run r m { s with t := List.replicate m true, b := true :: s.b } rfl
    exact ((Steps.head (l := .rB r) (s := s) (by stp) h1).of_eq (by omega)).trans_eq
      (by simp [List.replicate_succ'])

theorem gC_run (r : Bool) : ∀ (m : ℕ) (s : Cf), s.c = List.replicate m true →
    Steps (m + 1) (.gC r) s (.rC r) { s with
        c := [], t := List.replicate m true ++ s.t, w := (rep (blk 2) m).reverse ++ s.w }
  | 0, s, h => Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := gC_run r m { s with
        c := List.replicate m true, t := true :: s.t, w := (blk 2).reverse ++ s.w } rfl
    exact ((Steps.head (l := .gC r) (s := s) (by stp) h1).of_eq (by omega)).trans_eq
      (by simp [List.replicate_succ', rep_succ])

-- Where the second gap loop of a row goes when it is done.
@[nolint docBlame]
def rowNext (r : Bool) : Lab := if r then .pairS else .gA true

@[simp] theorem rowNext_true : rowNext true = .pairS := rfl
@[simp] theorem rowNext_false : rowNext false = .gA true := rfl

theorem rC_run (r : Bool) : ∀ (m : ℕ) (s : Cf), s.t = List.replicate m true →
    Steps (m + 1) (.rC r) s (rowNext r) { s with
        t := [], c := (if r then [true] else []) ++ List.replicate m true ++ s.c,
        w := rowEnd.reverse ++ s.w }
  | 0, s, h => by cases r <;> exact Steps.one (by stp)
  | m + 1, s, h => by
    have h1 := rC_run r m { s with t := List.replicate m true, c := true :: s.c } rfl
    refine ((Steps.head (l := .rC r) (s := s) (by stp) h1).of_eq (by omega)).trans_eq ?_
    cases r <;> simp [List.replicate_succ']

theorem fin_ok (s : Cf) (h : s.x = []) : Steps 1 .fin s .mv s := Steps.one (by stp)

theorem fin_fail (s : Cf) {b : Bool} {r : List Bool} (h : s.x = b :: r) :
    ∃ s', Steps 1 .fin s .fail s' ∧ s'.o = s.o := by
  refine ⟨{ s with x := r }, Steps.one ?_, rfl⟩
  cases b <;> stp

theorem mv_run : ∀ (w : List Bool) (s : Cf), s.w = w →
    Steps (w.length + 1) .mv s .done { s with w := [], o := true :: (w.reverse ++ s.o) }
  | [], s, h => Steps.one (by stp)
  | b :: w, s, h => by
    have h1 := mv_run w { s with w := w, o := b :: s.o } rfl
    refine ((Steps.head (l := .mv) (s := s) ?_ h1).of_eq (by simp; omega)).trans_eq (by simp)
    cases b <;> stp

theorem fail_run (s : Cf) : Steps 1 .fail s .done { s with o := false :: s.o } :=
  Steps.one (by stp)

theorem rowS_end (s : Cf) (h : s.rm = []) : Steps 1 .rowS s .fin s := Steps.one (by stp)

theorem rowS_next (s : Cf) {r : List Bool} (h : s.rm = true :: r) :
    Steps 1 .rowS s .cpB { s with rm := r } := Steps.one (by stp)

/-! ### One row of the matrix -/

-- The bits of a row with gaps `i`, `β`, `γ` around its two entries.
@[nolint docBlame]
def rowG (i β γ : ℕ) (r : Bool) : List Bool :=
  rep (blk 2) i ++ blk 0 ++ rep (blk 2) β ++ blk (if r then 1 else 0) ++ rep (blk 2) γ ++ rowEnd

theorem emitRow_run (r : Bool) (i β γ : ℕ) (s : Cf) (ha : s.a = List.replicate i true)
    (hb : s.b = List.replicate β true) (hc : s.c = List.replicate γ true) (ht : s.t = []) :
    Steps (2 * (i + β + γ) + 6) (.gA r) s (rowNext r)
      { s with
          c := (if r then [true] else []) ++ List.replicate γ true,
          w := (rowG i β γ r).reverse ++ s.w } := by
  have h := (((((gA_run r i s ha).trans (rA_run r i _ (by simp [ht]))).trans
    (gB_run r β _ hb)).trans (rB_run r β _ (by simp))).trans (gC_run r γ _ hc)).trans
    (rC_run r γ _ (by simp))
  refine (h.of_eq (by omega)).trans_eq ?_
  cases s
  simp_all [rowG, List.reverse_append, List.append_assoc]

/-! ### The pairs of one row -/

-- The output of the pair loop on bits `bs`, with gaps `i`, `β - 1`, `γ` for the first one.
@[nolint docBlame]
def innerOut (i : ℕ) : ℕ → ℕ → List Bool → List Bool
  | β + 1, γ, c :: bs =>
    (if c then rowG i β γ false ++ rowG i β γ true else []) ++ innerOut i β (γ + 1) bs
  | _, _, _ => []

theorem inner_ok (i D : ℕ) : ∀ (β γ : ℕ) (bs rest : List Bool) (s : Cf), β + γ = D →
    bs.length = β → s.a = List.replicate i true → s.b = List.replicate β true →
    s.c = List.replicate γ true → s.t = [] → s.x = bs ++ rest →
    ∃ m ≤ β * (4 * (i + D) + 9) + 1, Steps m .pairS s .rowE
      { s with
          x := rest, b := [], c := List.replicate D true, w := (innerOut i β γ bs).reverse ++ s.w }
  | 0, γ, [], rest, s, hD, _, ha, hb, hc, ht, hx => by
    refine ⟨1, by omega, (Steps.one (s' := { s with b := [] }) (by stp)).trans_eq ?_⟩
    cases s; simp_all [innerOut]
  | β + 1, γ, c :: bs, rest, s, hD, hl, ha, hb, hc, ht, hx => by
    simp only [List.length_cons, add_left_inj] at hl
    have hb' : s.b = true :: List.replicate β true := by rw [hb, List.replicate_succ]
    clear hb
    cases c with
    | false =>
      obtain ⟨m, hm, h⟩ := inner_ok i D β (γ + 1) bs rest
        { s with x := bs ++ rest, b := List.replicate β true, c := true :: s.c } (by omega) hl
        ha rfl (by simp [hc, List.replicate_succ]) ht rfl
      refine ⟨1 + m, by nlinarith, (Steps.head (by stp) h).trans_eq ?_⟩
      simp [innerOut]
    | true =>
      have h1 := emitRow_run false i β γ
        { s with x := bs ++ rest, b := List.replicate β true } ha rfl hc ht
      have h2 := emitRow_run true i β γ { s with
          x := bs ++ rest, b := List.replicate β true, c := [] ++ List.replicate γ true,
          w := (rowG i β γ false).reverse ++ s.w } ha rfl (by simp) ht
      obtain ⟨m, hm, h3⟩ := inner_ok i D β (γ + 1) bs rest
        { s with
            x := bs ++ rest, b := List.replicate β true, c := [true] ++ List.replicate γ true,
            w := (rowG i β γ true).reverse ++ ((rowG i β γ false).reverse ++ s.w) }
        (by omega) hl ha rfl (by simp [List.replicate_succ]) ht rfl
      have h := Steps.head (l := .pairS) (s := s) (by stp) ((h1.trans h2).trans h3)
      refine ⟨_, ?_, h.trans_eq ?_⟩
      · have : β + γ + 1 = D := by omega
        nlinarith
      · simp [innerOut, List.reverse_append, List.append_assoc]

theorem inner_fail (i D : ℕ) : ∀ (β γ : ℕ) (xs : List Bool) (s : Cf), β + γ = D →
    xs.length < β → s.a = List.replicate i true → s.b = List.replicate β true →
    s.c = List.replicate γ true → s.t = [] → s.x = xs →
    ∃ m ≤ β * (4 * (i + D) + 9) + 1, ∃ s', Steps m .pairS s .fail s' ∧ s'.o = s.o
  | 0, _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | β + 1, γ, [], s, hD, hl, ha, hb, hc, ht, hx => by
    have hb' : s.b = true :: List.replicate β true := by rw [hb, List.replicate_succ]
    clear hb
    exact ⟨1, by nlinarith, { s with b := List.replicate β true }, Steps.one (by stp), rfl⟩
  | β + 1, γ, c :: xs, s, hD, hl, ha, hb, hc, ht, hx => by
    simp only [List.length_cons, add_lt_add_iff_right] at hl
    have hb' : s.b = true :: List.replicate β true := by rw [hb, List.replicate_succ]
    clear hb
    cases c with
    | false =>
      obtain ⟨m, hm, s', h, ho⟩ := inner_fail i D β (γ + 1) xs
        { s with x := xs, b := List.replicate β true, c := true :: s.c } (by omega) hl
        ha rfl (by simp [hc, List.replicate_succ]) ht rfl
      exact ⟨1 + m, by nlinarith, s', Steps.head (by stp) h, ho⟩
    | true =>
      have h1 := emitRow_run false i β γ { s with x := xs, b := List.replicate β true } ha rfl hc ht
      have h2 := emitRow_run true i β γ { s with
          x := xs, b := List.replicate β true, c := [] ++ List.replicate γ true,
          w := (rowG i β γ false).reverse ++ s.w } ha rfl (by simp) ht
      obtain ⟨m, hm, s', h3, ho⟩ := inner_fail i D β (γ + 1) xs
        { s with
            x := xs, b := List.replicate β true, c := [true] ++ List.replicate γ true,
            w := (rowG i β γ true).reverse ++ ((rowG i β γ false).reverse ++ s.w) }
        (by omega) hl ha rfl (by simp [List.replicate_succ]) ht rfl
      have h := Steps.head (l := .pairS) (s := s) (by stp) ((h1.trans h2).trans h3)
      refine ⟨_, ?_, s', h, ho⟩
      have : β + γ + 1 = D := by omega
      nlinarith

/-! ### All rows -/

-- The output of the row loop on `q` rows from row `i`, reading bits `xs`.
@[nolint docBlame]
def rowsAll (i : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | q + 1, xs => innerOut i q 0 (xs.take q) ++ rowsAll (i + 1) q (xs.drop q)

theorem rows_ok (N : ℕ) : ∀ (q i : ℕ) (xs rest : List Bool) (s : Cf), i + q = N →
    xs.length = (pairs q).length → s.rm = List.replicate q true → s.a = List.replicate i true →
    s.b = [] → s.c = [] → s.t = [] → s.x = xs ++ rest →
    ∃ m ≤ q * (4 * N * N + 12 * N + 5) + 1, Steps m .rowS s .fin
      { s with
          x := rest, rm := [], a := List.replicate N true, w := (rowsAll i q xs).reverse ++ s.w }
  | 0, i, xs, rest, s, hN, hl, hr, ha, hb, hc, ht, hx => by
    have h0 : (pairs 0).length = 0 := rfl
    have hxs : xs = [] := List.length_eq_zero_iff.mp (hl.trans h0)
    subst hxs
    refine ⟨1, by omega, (Steps.one (s' := s) (by stp)).trans_eq ?_⟩
    cases s; simp_all [rowsAll]
  | q + 1, i, xs, rest, s, hN, hl, hr, ha, hb, hc, ht, hx => by
    have hl' : xs.length = (pairs q).length + q := by rw [hl, length_pairs_succ]
    have hr' : s.rm = true :: List.replicate q true := by rw [hr, List.replicate_succ]
    clear hr
    have h1 := rowS_next s hr'
    have h2 := cpB_run q { s with rm := List.replicate q true } rfl
    have h3 := cpR_run q { s with
        rm := [], b := List.replicate q true ++ s.b, t := List.replicate q true ++ s.t
            } (by simp [ht])
    obtain ⟨m4, hm4, h4⟩ := inner_ok i q q 0 (xs.take q) (xs.drop q ++ rest) { s with
        rm := List.replicate q true ++ [], b := List.replicate q true ++ s.b, t := []
            } (by omega) (by rw [List.length_take]; omega) ha (by simp [hb]) (by simp [hc]) rfl (by
                simp only [hx]; rw [← List.append_assoc, List.take_append_drop])
    have h5 := rowE_run q { s with
        x := xs.drop q ++ rest, rm := List.replicate q true ++ [], b := [],
        c := List.replicate q true, t := [], w := (innerOut i q 0 (xs.take q)).reverse ++ s.w } rfl
    obtain ⟨m6, hm6, h6⟩ := rows_ok N q (i + 1) (xs.drop q) rest { s with
        x := xs.drop q ++ rest, rm := List.replicate q true ++ [], b := [], c := [], t := [],
        a := true :: s.a, w := (innerOut i q 0 (xs.take q)).reverse ++ s.w
            } (by omega) (by rw [List.length_drop]; omega) (by simp) (by simp [ha,
                List.replicate_succ]) rfl rfl rfl rfl
    have h := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
    refine ⟨_, ?_, h.trans_eq ?_⟩
    · have hiq : i + q + 1 = N := by omega
      have hq : q ≤ N := by omega
      have : q * (i + q) ≤ N * N := Nat.mul_le_mul hq (by omega)
      nlinarith
    · simp [rowsAll, List.reverse_append, List.append_assoc, hb, hc, ht]

theorem rows_fail (N : ℕ) : ∀ (q i : ℕ) (xs : List Bool) (s : Cf), i + q = N →
    xs.length < (pairs q).length → s.rm = List.replicate q true → s.a = List.replicate i true →
    s.b = [] → s.c = [] → s.t = [] → s.x = xs →
    ∃ m ≤ q * (4 * N * N + 12 * N + 5) + 1, ∃ s', Steps m .rowS s .fail s' ∧ s'.o = s.o
  | 0, _, _, _, _, hl, _, _, _, _, _, _ => by
    have h0 : (pairs 0).length = 0 := rfl
    omega
  | q + 1, i, xs, s, hN, hl, hr, ha, hb, hc, ht, hx => by
    have hl' : xs.length < (pairs q).length + q := by rw [← length_pairs_succ]; exact hl
    have hr' : s.rm = true :: List.replicate q true := by rw [hr, List.replicate_succ]
    clear hr
    have h1 := rowS_next s hr'
    have h2 := cpB_run q { s with rm := List.replicate q true } rfl
    have h3 := cpR_run q { s with
        rm := [], b := List.replicate q true ++ s.b, t := List.replicate q true ++ s.t
            } (by simp [ht])
    have hiq : i + q + 1 = N := by omega
    have hq : q ≤ N := by omega
    have hmul : q * (i + q) ≤ N * N := Nat.mul_le_mul hq (by omega)
    by_cases hshort : xs.length < q
    · obtain ⟨m4, hm4, s', h4, ho⟩ := inner_fail i q q 0 xs { s with
        rm := List.replicate q true ++ [], b := List.replicate q true ++ s.b, t := []
            } (by omega) hshort ha (by simp [hb]) (by simp [hc]) rfl (by simp [hx])
      refine ⟨_, ?_, s', (((h1.trans h2).trans h3).trans h4), ho⟩
      nlinarith
    · obtain ⟨m4, hm4, h4⟩ := inner_ok i q q 0 (xs.take q) (xs.drop q) { s with
        rm := List.replicate q true ++ [], b := List.replicate q true ++ s.b, t := []
            } (by omega) (by rw [List.length_take]; omega) ha (by simp [hb]) (by simp [hc]) rfl (by
                simp [hx])
      have h5 := rowE_run q { s with
          x := xs.drop q, rm := List.replicate q true ++ [], b := [], c := List.replicate q true,
          t := [], w := (innerOut i q 0 (xs.take q)).reverse ++ s.w } rfl
      obtain ⟨m6, hm6, s', h6, ho⟩ := rows_fail N q (i + 1) (xs.drop q) { s with
          x := xs.drop q, rm := List.replicate q true ++ [], b := [], c := [], t := [],
          a := true :: s.a, w := (innerOut i q 0 (xs.take q)).reverse ++ s.w
              } (by omega) (by rw [List.length_drop]; omega) (by simp) (by simp [ha,
                  List.replicate_succ]) rfl rfl rfl rfl
      refine ⟨_, ?_, s', ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6, ho⟩
      nlinarith

/-! ### Output lengths -/

theorem length_rep (ys : List Bool) : ∀ n, (rep ys n).length = n * ys.length
  | 0 => by simp [rep]
  | n + 1 => by rw [rep_succ, List.length_append, length_rep ys n]; ring

theorem length_blk_le : ∀ (e : ℕ), e ≤ 2 → (blk e).length ≤ 40
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | _ + 3, h => by omega

theorem length_blk_two : (blk 2).length = 40 := by decide

theorem length_rowEnd : rowEnd.length = 4 := by decide

theorem length_rowG_le (i β γ : ℕ) (r : Bool) :
    (rowG i β γ r).length ≤ 40 * (i + β + γ) + 36 := by
  have h0 : (blk 0).length = 8 := by decide
  have h1 : (blk 1).length = 24 := by decide
  cases r <;>
  · simp only [rowG, List.length_append, length_rep, length_blk_two, length_rowEnd, h0, h1,
      Bool.false_eq_true, ↓reduceIte]
    omega

theorem length_innerOut_le (i : ℕ) : ∀ (β γ : ℕ) (bs : List Bool),
    (innerOut i β γ bs).length ≤ bs.length * (80 * (i + β + γ) + 72)
  | 0, _, _ => by simp [innerOut]
  | β + 1, γ, [] => by simp [innerOut]
  | β + 1, γ, c :: bs => by
    have ih := length_innerOut_le i β (γ + 1) bs
    have h1 := length_rowG_le i β γ false
    have h2 := length_rowG_le i β γ true
    simp only [innerOut, List.length_append, List.length_cons]
    split
    · simp only [List.length_append]
      have : i + β + (γ + 1) = i + (β + 1) + γ := by omega
      rw [this] at ih
      nlinarith
    · have : i + β + (γ + 1) = i + (β + 1) + γ := by omega
      rw [this] at ih
      simp only [List.length_nil, zero_add]
      nlinarith

theorem length_rowsAll_le (N : ℕ) : ∀ (q i : ℕ) (xs : List Bool), i + q ≤ N →
    (rowsAll i q xs).length ≤ xs.length * (80 * N + 72)
  | 0, _, _, _ => by simp [rowsAll]
  | q + 1, i, xs, h => by
    have h1 := length_innerOut_le i q 0 (xs.take q)
    have h2 := length_rowsAll_le N q (i + 1) (xs.drop q) (by omega)
    simp only [rowsAll, List.length_append]
    have ht : (xs.take q).length + (xs.drop q).length = xs.length := by simp; omega
    have : (xs.take q).length * (80 * (i + q + 0) + 72) ≤ (xs.take q).length * (80 * N + 72) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-! ### The whole run -/

-- The initial stacks.
@[nolint docBlame]
def init (x : List Bool) : Cf := ⟨x, [], [], [], [], [], [], [], [], []⟩

theorem readUnaryLength_eq_none : ∀ {x : List Bool}, readUnaryLength x = none →
    x = List.replicate x.length true
  | [], _ => rfl
  | false :: _, h => by simp [readUnaryLength] at h
  | true :: r, h => by
    simp only [readUnaryLength, Option.map_eq_none_iff] at h
    have ih := List.eq_replicate_iff.1 (readUnaryLength_eq_none h)
    exact List.eq_replicate_iff.2 ⟨rfl, by simpa using ih.2⟩

theorem zip_append_left {α β : Type} : ∀ (l₁ l₂ : List α) (xs : List β),
    (l₁ ++ l₂).zip xs = l₁.zip (xs.take l₁.length) ++ l₂.zip (xs.drop l₁.length)
  | [], _, _ => by simp
  | _ :: _, _, [] => by simp
  | a :: l₁, l₂, x :: xs => by simp [zip_append_left l₁ l₂ xs]

theorem filter_lt_range (i : ℕ) : ∀ q : ℕ,
    (List.range (i + 1 + q)).reverse.filter (i < ·) = (List.range q).reverse.map (i + 1 + ·)
  | 0 => by
    simp only [Nat.add_zero, List.range_zero, List.reverse_nil, List.map_nil,
      List.filter_eq_nil_iff, List.mem_reverse, List.mem_range, decide_eq_true_eq, not_lt]
    intro a ha
    omega
  | q + 1 => by
    rw [show i + 1 + (q + 1) = (i + 1 + q) + 1 by omega, List.range_succ, List.reverse_append,
      List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.map_cons]
    rw [List.filter_cons_of_pos (by simp; omega), filter_lt_range i q]

theorem innerOut_eq (n i : ℕ) : ∀ (β γ : ℕ) (bs : List Bool), i + β + γ + 1 = n →
    innerOut i β γ bs =
      (((List.range β).reverse.map fun t => (i, i + 1 + t)).zip bs).flatMap (pairBits n)
  | 0, _, _, _ => by simp [innerOut]
  | β + 1, γ, [], _ => by simp [innerOut]
  | β + 1, γ, c :: bs, h => by
    rw [innerOut, innerOut_eq n i β (γ + 1) bs (by omega), List.range_succ, List.reverse_append]
    have hr : ∀ r, rowBits n i (i + 1 + β) r = rowG i β γ r := by
      intro r
      simp only [rowBits, rowG]
      rw [show i + 1 + β - i - 1 = β by omega, show n - 1 - (i + 1 + β) = γ by omega]
    simp [pairBits, hr]

-- The pairs of the rows `i, …, i + q - 1` of a graph on `n` vertices.
@[nolint docBlame]
def rowsFrom (n i q : ℕ) : List (ℕ × ℕ) :=
  (List.range' i q).flatMap fun i' => ((List.range n).reverse.filter (i' < ·)).map (i', ·)

theorem rowsAll_eq (n : ℕ) : ∀ (q i : ℕ) (xs : List Bool), i + q = n →
    rowsAll i q xs = ((rowsFrom n i q).zip xs).flatMap (pairBits n)
  | 0, _, _, _ => by simp [rowsAll, rowsFrom]
  | q + 1, i, xs, h => by
    have hrow : ((List.range n).reverse.filter (i < ·)).map (i, ·) =
        (List.range q).reverse.map fun t => (i, i + 1 + t) := by
      rw [show n = i + 1 + q by omega, filter_lt_range, List.map_map]
      rfl
    have hfrom : rowsFrom n i (q + 1) =
        ((List.range q).reverse.map fun t => (i, i + 1 + t)) ++ rowsFrom n (i + 1) q := by
      rw [rowsFrom, List.range'_succ, List.flatMap_cons, hrow]
      rfl
    rw [rowsAll, hfrom, zip_append_left, List.flatMap_append,
      innerOut_eq n i q 0 _ (by omega), rowsAll_eq n q (i + 1) _ (by omega)]
    simp

theorem rowsAll_zero_eq (n : ℕ) (bits : List Bool) : rowsAll 0 n bits = rowsOut n bits := by
  rw [rowsAll_eq n n 0 bits (by omega), rowsOut]
  congr 2
  simp [rowsFrom, pairs, List.range_eq_range']

theorem walk_bound {k n b L : ℕ} (hL : k + n + b + 2 ≤ L) :
    (k + 1) + (n + 1) + (L + 1) + (n * (4 * n * n + 12 * n + 5) + 1) + 1 +
      (b * (80 * n + 72) + 1) + 1 ≤ 100 * (L + 1) ^ 3 := by
  have hn : n ≤ L := by omega
  have hb : b ≤ L := by omega
  have h1 : n * (n * n) ≤ L * (L * L) := Nat.mul_le_mul hn (Nat.mul_le_mul hn hn)
  have h2 : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have h3 : b * n ≤ L * L := Nat.mul_le_mul hb hn
  nlinarith

theorem walk_run (x : List Bool) :
    ∃ m ≤ 100 * (x.length + 1) ^ 3, ∃ s', Steps m .rdK (init x) .done s' ∧ s'.o = walkF x := by
  have hfail : ∀ {m L : ℕ} {s : Cf}, s.o = [] → m + 1 ≤ 100 * (L + 1) ^ 3 →
      (∃ s', Steps m .rdK (init x) .fail s' ∧ s'.o = s.o) →
      ∃ m' ≤ 100 * (L + 1) ^ 3, ∃ s', Steps m' .rdK (init x) .done s' ∧ s'.o = [false] := by
    rintro m L s hs hm ⟨s', h, ho⟩
    exact ⟨m + 1, hm, _, h.trans (fail_run s'), by simp [ho, hs]⟩
  rcases hk : readUnaryLength x with _ | ⟨k, r⟩
  · have hx := readUnaryLength_eq_none hk
    have hw : walkF x = [false] := by simp [walkF, decodeKG, hk]
    rw [hw]
    refine hfail (s := init x) rfl ?_ (rdK_fail x.length (init x) hx)
    nlinarith [Nat.le_self_pow (n := 3) (by norm_num) (x.length + 1)]
  have hx := (readUnaryLength_eq_some_iff x k r).1 hk
  have h1 := rdK_run r k (init x) hx
  rcases hn : readUnaryLength r with _ | ⟨n, bits⟩
  · have hr := readUnaryLength_eq_none hn
    have hw : walkF x = [false] := by simp [walkF, decodeKG, hk, hn]
    rw [hw]
    obtain ⟨s', h2, ho⟩ := rdN_fail r.length
      { init x with x := r, kc := List.replicate k true ++ (init x).kc } hr
    refine hfail (s := init x) rfl ?_ ⟨_, h1.trans h2, ho⟩
    have : x.length = k + 1 + r.length := by rw [hx]; simp; omega
    nlinarith [Nat.le_self_pow (n := 3) (by norm_num) (x.length + 1)]
  have hr := (readUnaryLength_eq_some_iff r n bits).1 hn
  have hdec : decodeKG x = some (k, n, bits) := by simp [decodeKG, hk, hn]
  have hL : x.length = k + n + bits.length + 2 := by rw [hx, hr]; simp; omega
  have h2 := rdN_run bits n { init x with x := r, kc := List.replicate k true ++ (init x).kc } hr
  have hB := walk_bound (k := k) (n := n) (b := bits.length) (L := x.length) (by omega)
  set s2 : Cf := ⟨bits, [], List.replicate k true, List.replicate n true, List.replicate n true,
    [], [], [], [], []⟩ with hs2
  have h12 : Steps (k + 1 + (n + 1)) .rdK (init x) .cmp s2 :=
    (h1.trans h2).trans_eq (by simp [hs2, init])
  by_cases hkn : k ≤ n
  · have h3 := cmp_ok (n - k) k s2 rfl (by simp [hs2]; omega)
    set P := (pairs n).length with hP
    by_cases hge : P ≤ bits.length
    · obtain ⟨m4, hm4, h4⟩ := rows_ok n n 0 (bits.take P) (bits.drop P)
        { s2 with kc := [], nn := List.replicate (n - k) true } (by omega) (by simp; omega)
        rfl rfl rfl rfl rfl (by simp [hs2])
      have hW := length_rowsAll_le n n 0 (bits.take P) (by omega)
      have hWb : (bits.take P).length ≤ bits.length := by simp
      by_cases heq : bits.length = P
      · have hd : bits.drop P = [] := by simp; omega
        have htk : bits.take P = bits := by simp; omega
        have h5 := fin_ok
            { s2 with
                kc := [], nn := List.replicate (n - k) true, x := bits.drop P, rm := [],
                a := List.replicate n true, w := (rowsAll 0 n (bits.take P)).reverse ++ s2.w } hd
        have h6 := mv_run _
            { s2 with
                kc := [], nn := List.replicate (n - k) true, x := bits.drop P, rm := [],
                a := List.replicate n true, w := (rowsAll 0 n (bits.take P)).reverse ++ s2.w } rfl
        refine ⟨_, ?_, _, (((h12.trans h3).trans h4).trans h5).trans h6, ?_⟩
        · have := hW.trans (Nat.mul_le_mul_right (80 * n + 72) hWb)
          simp only [hs2, List.length_append, List.length_reverse, List.length_nil, add_zero]
          omega
        · simp only [walkF, hdec, hkn, true_and, heq]
          simp [htk, rowsAll_zero_eq n bits, hs2, ← hP]
      · obtain ⟨b, r', hbr⟩ : ∃ b r', bits.drop P = b :: r' := by
          cases hdr : bits.drop P with
          | nil => simp at hdr; omega
          | cons b r' => exact ⟨b, r', rfl⟩
        obtain ⟨s5, h5, ho5⟩ := fin_fail
            { s2 with
                kc := [], nn := List.replicate (n - k) true, x := bits.drop P, rm := [],
                a := List.replicate n true, w := (rowsAll 0 n (bits.take P)).reverse ++ s2.w } hbr
        refine ⟨_, ?_, _, ((((h12.trans h3).trans h4).trans h5).trans (fail_run s5)), ?_⟩
        · omega
        · have hne : ¬ bits.length = (pairs n).length := by omega
          simp only [walkF, hdec, hkn, true_and, hne, ↓reduceIte]
          simp [ho5, hs2]
    · obtain ⟨m4, hm4, s4, h4, ho4⟩ := rows_fail n n 0 bits
        { s2 with kc := [], nn := List.replicate (n - k) true } (by omega) (by omega)
        rfl rfl rfl rfl rfl rfl
      refine ⟨_, ?_, _, ((h12.trans h3).trans h4).trans (fail_run s4), ?_⟩
      · omega
      · have hne : ¬ bits.length = (pairs n).length := by omega
        simp only [walkF, hdec, hkn, true_and, hne, ↓reduceIte]
        simp [ho4, hs2]
  · obtain ⟨s3, h3, ho3⟩ := cmp_fail (k - n - 1) n s2 rfl (by simp [hs2]; omega)
    refine ⟨_, ?_, _, (h12.trans h3).trans (fail_run s3), ?_⟩
    · omega
    · simp only [walkF, hdec, hkn, false_and, ↓reduceIte]
      simp [ho3, hs2]

-- The machine as a host component.
@[nolint docBlame]
abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  finΓ _ := inferInstanceAs (Fintype Bool)
  L := Lab
  prog := prog
  ks := [.X, .O, .Kc, .N, .Rm, .A, .B, .C, .T, .W]
  ks_nodup := by decide
  mem_ks k := by cases k <;> simp

theorem isPolyTime_walkF : IsPolyTime walkF := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := comp) (cX := K.X) (cO := K.O)
    (gX := id) (start := Lab.rdK) (done := Lab.done) (Equiv.refl Bool) walkF
    (Polynomial.C 100 * (Polynomial.X + 1) ^ 3) rfl
  intro x
  obtain ⟨m, hm, s', h, ho⟩ := walk_run x
  obtain ⟨v', hr⟩ := h false
  have hi : update (fun _ => ([] : List Bool)) K.X (x.map id) = (init x).st := by
    funext k; cases k <;> simp [init, Cf.st]
  refine ⟨v', s'.st, ⟨m, ?_, ?_⟩, ?_⟩
  · simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add] using hm
  · change Run prog m _ _
    rw [hi]
    exact hr
  · simp [ho]

/-! ### Finite-state passes -/

open Cslib.Complexity.PolynomialEncoding.StreamScan

-- `encodeNat` of the length.
theorem isPolyTime_lenBin : IsPolyTime fun z : List Bool => Computability.encodeNat z.length := by
  let c := Cslib.Complexity.PolynomialEncoding.UnaryNat.component false
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := Cslib.Complexity.PolynomialEncoding.UnaryNat.run_raw x.length []
    false S (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

-- A constant.
theorem isPolyTime_const (c : List Bool) : IsPolyTime fun _ : List Bool => c := by
  have h := polyScan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) ()
  have he : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext z
    induction z with
    | nil => rfl
    | cons b z ih => simpa [scan] using ih
  rwa [he] at h

-- A homomorphism.
theorem isPolyTime_hom (g : Bool → List Bool) : IsPolyTime fun z : List Bool => z.flatMap g := by
  have h := polyScan (fun (_ : Unit) (b : Bool) => ((), g b)) (fun _ => []) ()
  have he : scan (fun (_ : Unit) (b : Bool) => ((), g b)) (fun _ => []) () =
      fun z => z.flatMap g := by
    funext z
    induction z with
    | nil => rfl
    | cons b z ih => simp [scan, ih]
  rwa [he] at h

theorem isPolyTime_dbl : IsPolyTime dbl := isPolyTime_hom _

-- The first bit.
@[nolint docBlame]
def headStep : Bool → Bool → Bool × List Bool
  | true, b => (false, [b])
  | false, _ => (false, [])

-- Everything after the first bit.
@[nolint docBlame]
def tailStep : Bool → Bool → Bool × List Bool
  | true, _ => (false, [])
  | false, c => (false, [c])

theorem scan_head_false (z : List Bool) : scan headStep (fun _ => []) false z = [] := by
  induction z with
  | nil => rfl
  | cons b z ih => simpa [scan, headStep] using ih

theorem scan_tail_false (z : List Bool) : scan tailStep (fun _ => []) false z = z := by
  induction z with
  | nil => rfl
  | cons b z ih => simpa [scan, tailStep] using ih

theorem scan_head_cons (b : Bool) (z : List Bool) :
    scan headStep (fun _ => []) true (b :: z) = [b] := by
  simp [scan, headStep, scan_head_false]

theorem scan_tail_cons (b : Bool) (z : List Bool) :
    scan tailStep (fun _ => []) true (b :: z) = z := by
  simp [scan, tailStep, scan_tail_false]

-- The ones of the first unary number (`unK`) or of the second (`unN`).
@[nolint docBlame]
def unStep (second : Bool) : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, if second then [] else [true])
  | 0, false => (1, [])
  | 1, true => (1, if second then [true] else [])
  | 1, false => (2, [])
  | 2, _ => (2, [])

theorem scan_un_two (second : Bool) (z : List Bool) :
    scan (unStep second) (fun _ => []) 2 z = [] := by
  induction z with
  | nil => rfl
  | cons b z ih => simpa [scan, unStep] using ih

theorem scan_un_one (second : Bool) (n : ℕ) (z : List Bool) :
    scan (unStep second) (fun _ => []) 1 (List.replicate n true ++ false :: z) =
      if second then List.replicate n true else [] := by
  induction n with
  | zero => simp [scan, unStep, scan_un_two]
  | succ n ih => cases second <;> simp_all [scan, unStep, List.replicate_succ]

theorem scan_un (second : Bool) (k n : ℕ) (z : List Bool) :
    scan (unStep second) (fun _ => []) 0
      (List.replicate k true ++ false :: (List.replicate n true ++ false :: z)) =
      if second then List.replicate n true else List.replicate k true := by
  induction k with
  | zero => cases second <;> simp [scan, unStep, scan_un_one]
  | succ k ih => cases second <;> simp_all [scan, unStep, List.replicate_succ]

-- Copy the payload of the frame after a set flag and everything after it; drop all otherwise.
@[nolint docBlame]
def selStep : Fin 5 → Bool → Fin 5 × List Bool
  | 0, b => (if b then 1 else 4, [])
  | 1, b => (if b then 2 else 3, [])
  | 2, c => (1, [c])
  | 3, c => (3, [c])
  | 4, _ => (4, [])

theorem scan_sel_copy (z : List Bool) : scan selStep (fun _ => []) 3 z = z := by
  induction z with
  | nil => rfl
  | cons b z ih => simpa [scan, selStep] using ih

theorem scan_sel_drop (z : List Bool) : scan selStep (fun _ => []) 4 z = [] := by
  induction z with
  | nil => rfl
  | cons b z ih => simpa [scan, selStep] using ih

theorem scan_sel_frame (u z : List Bool) :
    scan selStep (fun _ => []) 1 (delimit u ++ z) = u ++ z := by
  induction u with
  | nil => simp [delimit, scan, selStep, scan_sel_copy]
  | cons c u ih => simpa [delimit, scan, selStep] using ih

theorem scan_sel (b : Bool) (u z : List Bool) :
    scan selStep (fun _ => []) 0 (b :: (delimit u ++ z)) = if b then u ++ z else [] := by
  cases b
  · simp [scan, selStep, scan_sel_drop]
  · simp [scan, selStep, scan_sel_frame]

/-! ### The encoding of the fragment instance -/

theorem bitEncode_list_eq {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [List.flatMap, List.map_map, Function.comp_def]

theorem flatMap_two (f : ℕ → ℕ) : ∀ l : List ℕ, (∀ t ∈ l, f t = 2) →
    l.flatMap (fun t => blk (f t)) = rep (blk 2) l.length
  | [], _ => by simp [rep]
  | a :: l, h => by
    rw [List.flatMap_cons, h a (by simp), flatMap_two f l (fun t ht => h t (by simp [ht])),
      List.length_cons, rep_succ]

theorem range_split {n i j : ℕ} (hij : i < j) (hj : j < n) :
    List.range n = List.range' 0 i ++ ([i] ++ (List.range' (i + 1) (j - i - 1) ++
      ([j] ++ List.range' (j + 1) (n - 1 - j)))) := by
  have h1 : [j] ++ List.range' (j + 1) (n - 1 - j) = List.range' j (n - j) := by
    rw [show n - j = 1 + (n - 1 - j) by omega, ← List.range'_append]
    simp
  have h2 : List.range' (i + 1) (j - i - 1) ++ List.range' j (n - j) =
      List.range' (i + 1) (n - i - 1) := by
    rw [show n - i - 1 = (j - i - 1) + (n - j) by omega, ← List.range'_append]
    congr 2
    omega
  have h3 : [i] ++ List.range' (i + 1) (n - i - 1) = List.range' i (n - i) := by
    rw [show n - i = 1 + (n - i - 1) by omega, ← List.range'_append]
    simp
  rw [h1, h2, h3, List.range_eq_range', show n = i + (n - i) by omega, ← List.range'_append]
  simp

theorem rowBits_eq {n i j : ℕ} (hij : i < j) (hj : j < n) (b : Bool) :
    dbl (dbl (delimit (bitEncode (fragRow n i j b)))) = rowBits n i j b := by
  have key : ∀ e : ℕ, dbl (dbl (dbl (delimit (bitEncode e)))) = blk e := by
    intro e
    rw [delimit_eq_dbl, BinaryNatEncoding.bitEncode_nat]
    simp only [dbl_append]
    rfl
  rw [delimit_eq_dbl (bitEncode (fragRow n i j b)), bitEncode_list_eq, fragRow, List.flatMap_map,
    dbl_append, dbl_append, dbl_flatMap, dbl_flatMap, dbl_flatMap]
  simp only [key]
  rw [range_split hij hj]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hij.ne', ↓reduceIte]
  have two : ∀ t, t ≠ i → t ≠ j →
      (if t = i then 0 else if t = j then (if b then 1 else 0) else 2) = 2 := by
    intro t hi hj
    simp [hi, hj]
  rw [flatMap_two _ _ (fun t ht => by simp at ht; exact two t (by omega) (by omega)),
    flatMap_two _ _ (fun t ht => by simp at ht; exact two t (by omega) (by omega)),
    flatMap_two _ _ (fun t ht => by simp at ht; exact two t (by omega) (by omega))]
  simp only [List.length_range', rowBits, rowEnd, List.append_assoc]

theorem rows_bits (n : ℕ) (bits : List Bool) :
    dbl (dbl (bitEncode (fragRows n bits))) = rowsOut n bits := by
  rw [bitEncode_list_eq, fragRows, List.flatMap_assoc, dbl_flatMap, dbl_flatMap, rowsOut]
  apply List.flatMap_congr
  rintro ⟨⟨i, j⟩, c⟩ hm
  have hp := (mem_pairs).1 (List.of_mem_zip hm).1
  cases c
  · simp [pairBits]
  · simp [pairBits, rowBits_eq hp.1 hp.2]

theorem bitEncode_fragInstance (k n : ℕ) (bits : List Bool) :
    bitEncode (fragInstance k n bits) =
      dbl (dbl (Computability.encodeNat n)) ++ [true, false] ++ rowsOut n bits ++ [true, false] ++
        dbl (Computability.encodeNat k) ++ [false] ++
          (List.replicate n true).flatMap fun _ => [true, true, false] := by
  change delimit (delimit (Computability.encodeNat n) ++ (delimit (bitEncode (fragRows n bits)) ++
    Computability.encodeNat k)) ++ bitEncode (List.replicate n 1) = _
  have h1 : dbl (Computability.encodeNat 1) = [true, true] := rfl
  rw [← rows_bits, bitEncode_list_eq (List.replicate n 1)]
  simp [delimit_eq_dbl, List.flatMap_replicate, List.append_assoc, h1]

/-! ### Assembly -/

-- The ones of `k` and of `n`.
@[nolint docBlame]
def unK (x : List Bool) : List Bool := scan (unStep false) (fun _ => []) 0 x

@[nolint docBlame]
def unN (x : List Bool) : List Bool := scan (unStep true) (fun _ => []) 0 x

-- What comes before the rows, and after them.
@[nolint docBlame]
def preF (x : List Bool) : List Bool :=
  dbl (dbl (Computability.encodeNat (unN x).length)) ++ [true, false]

@[nolint docBlame]
def sufF (x : List Bool) : List Bool :=
  [true, false] ++ dbl (Computability.encodeNat (unK x).length) ++ [false] ++
    (unN x).flatMap fun _ => [true, true, false]

-- The input of the final selection.
@[nolint docBlame]
def selIn (x : List Bool) : List Bool :=
  scan headStep (fun _ => []) true (walkF x) ++
    (delimit (preF x) ++ (scan tailStep (fun _ => []) true (walkF x) ++ sufF x))

theorem fragMap_eq_scan (x : List Bool) : fragMap x = scan selStep (fun _ => []) 0 (selIn x) := by
  rcases hd : decodeKG x with _ | ⟨k, n, bits⟩
  · have hw : walkF x = [false] := by simp [walkF, hd]
    simp [fragMap, hd, selIn, hw, scan_head_cons, scan_tail_cons, scan_sel]
  · have hx := (decodeKG_eq_some_iff).1 hd
    by_cases hv : k ≤ n ∧ bits.length = (pairs n).length
    · have hw : walkF x = true :: rowsOut n bits := by simp [walkF, hd, hv]
      have hn : unN x = List.replicate n true := by
        simpa [unN, hx, encodeKG] using scan_un true k n bits
      have hk : unK x = List.replicate k true := by
        simpa [unK, hx, encodeKG] using scan_un false k n bits
      simp only [fragMap, hd, hv, and_self, ↓reduceIte, selIn, hw, scan_head_cons,
        scan_tail_cons, List.singleton_append, scan_sel, bitEncode_fragInstance, preF, sufF, hn,
        hk, List.length_replicate, List.append_assoc]
    · have hw : walkF x = [false] := by simp [walkF, hd, hv]
      simp [fragMap, hd, hv, selIn, hw, scan_head_cons, scan_tail_cons, scan_sel]

/-- **The fragment map is polynomial-time.** The map `fragMap` on bit strings, which sends a
graph instance $1^k\,0\,1^n\,0\,b$ with $k \le n$ and one bit per vertex pair to the canonical
encoding of its fragment instance `fragInstance k n b` and every other bit string to the empty
string, is computable in polynomial time.

Derived here: a counter machine walks the vertex pairs and writes the rows, within
$100 (|x| + 1)^3$ steps, and finite-state passes add the rest of the encoding. -/
theorem isPolyTime_fragMap : IsPolyTime fragMap := by
  have hN : IsPolyTime unN := polyScan _ _ _
  have hK : IsPolyTime unK := polyScan _ _ _
  have hpre : IsPolyTime preF :=
    polyAppend (((hN.comp isPolyTime_lenBin).comp isPolyTime_dbl).comp isPolyTime_dbl)
      (isPolyTime_const _)
  have hsuf : IsPolyTime sufF :=
    polyAppend (polyAppend (polyAppend (isPolyTime_const _) (hK.comp isPolyTime_lenBin |>.comp
      isPolyTime_dbl)) (isPolyTime_const _)) (hN.comp (isPolyTime_hom _))
  have hsel : IsPolyTime selIn :=
    polyAppend (isPolyTime_walkF.comp (polyScan _ _ _))
      (polyAppend (hpre.comp polyDelimit)
        (polyAppend (isPolyTime_walkF.comp (polyScan _ _ _)) hsuf))
  have h := hsel.comp (polyScan selStep (fun _ => []) 0)
  have he : (scan selStep (fun _ => []) 0 ∘ selIn) = fragMap := by
    funext x
    exact (fragMap_eq_scan x).symm
  rwa [he] at h

end Cslib.Complexity.Karp.VertexCoverFragments
