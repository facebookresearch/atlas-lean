/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.Matching.TwoSidedMatching
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Stable matchings as binary solutions and fractional primal–dual certificates

**Binary feasibility represents stability; fractional feasibility already gives optimality.**
On two finite sides with complete strict lists, a zero-one assignment matrix satisfies the
capacity and stability inequalities exactly when it represents a stable partial matching.
For real entries the row and column sums and the entries themselves form a dual certificate
of the same objective value. This does not assert that all feasible matrices are integral.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, pp. 190–191, gives the programs and asks
for correctness, duality and the stated fractional certificate. The proofs are supplied here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.StablePairProgram

open MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals Finset

variable {A B : Type*}

/-- **Binary incidence of a partial assignment.**
For any partial one-to-one assignment from A to B, its entry at $(i,j)$ is one if $i$ is
assigned to $j$, and zero otherwise. An unmatched participant has no unit entry.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, pp. 190–191, specifies the binary
variables; the encoding of partial bijections is defined here. -/
noncomputable def incidence (μ : A ≃. B) (i : A) (j : B) : ℝ := by
  classical exact if μ i = some j then 1 else 0

/-- **Mass on one strict side of a preference cutoff.**
For a finite type, a binary relation $T$, a real vector $z$ and an index $a$, sum $z_i$
over $i$ satisfying $T(i,a)$. Using strict preference for $T$ selects better partners;
reversing it selects worse ones. The cutoff itself is excluded when $T$ is irreflexive.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, p. 191, uses strict preference sums.
This finite-sum notation is defined here. -/
noncomputable def cut {I : Type*} [Fintype I] (T : I → I → Prop) (z : I → ℝ) (a : I) : ℝ := by
  classical exact ∑ i, if T i a then z i else 0

variable [Fintype A] [Fintype B]

/-- **Left-hand side of a pair's stability constraint.**
For strict complete orders $p,q$ on finite sides A and B, and real entries $x$, add the
entry $x_{ij}$ to the sum in row $i$ over partners better than $j$ and the sum in column
$j$ over partners better than $i$. A matched pair contributes its own entry exactly once.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, p. 191, displays (10.1), including the
matched-pair term. Its left-hand side is encoded here. -/
noncomputable def cover (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A)
    (x : A → B → ℝ) (i : A) (j : B) :=
  x i j + cut (p i).lt (x i) j + cut (q j).lt (fun k => x k j) i

/-- **Transpose of the stability-constraint coefficients.**
For finite sides, strict complete lists and real weights $g$ on pairs, add $g_{ij}$ to
the row and column sums over strictly worse partners than $j$ and $i$, respectively.
This is the term subtracted in the dual lower bound for entry $(i,j)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, p. 191, displays the reversed strict
comparisons and the own-pair term in the dual; the transpose identity is proved here. -/
noncomputable def reverseCover (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A)
    (g : A → B → ℝ) (i : A) (j : B) :=
  g i j + cut (Function.swap (p i).lt) (g i) j + cut (Function.swap (q j).lt) (fun k => g k j) i

/-- **Feasible fractional assignment.**
Take finite sides with complete strict preference lists $p,q$. A real matrix is feasible
when all entries are nonnegative, each row and column has sum at most one, and each pair's
stability left-hand side is at least one. Entry upper bounds of one follow from a row cap.
The objective being maximized is total entry mass.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, pp. 190–191, specifies the relaxation of
(10.1); the redundant entry upper bounds are recovered below. -/
structure Feasible (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A)
    (x : A → B → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ x i j
  row : ∀ i, ∑ j, x i j ≤ 1
  col : ∀ j, ∑ i, x i j ≤ 1
  pair : ∀ i j, 1 ≤ cover p q x i j

/-- **Feasible dual prices.**
For the same finite sides and complete strict orders $p,q$, the row prices $a_i$, column
prices $b_j$ and pair multipliers $g_{ij}$ are all nonnegative reals. For each cell,
$a_i+b_j$ minus the transposed stability sum must be at least one. The minimized cost is
the sum of row and column prices minus the total of the pair multipliers.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, p. 191, displays the dual program;
the multiplier signs and coefficients are verified by the gap calculation here. -/
structure Dual (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A)
    (a : A → ℝ) (b : B → ℝ) (g : A → B → ℝ) : Prop where
  rows : ∀ i, 0 ≤ a i
  cols : ∀ j, 0 ≤ b j
  pairs : ∀ i j, 0 ≤ g i j
  cost : ∀ i j, 1 ≤ a i + b j - reverseCover p q g i j

private theorem transpose_cut {I : Type*} [Fintype I] (T : I → I → Prop) (g x : I → ℝ) :
    ∑ a, g a * cut T x a = ∑ i, x i * cut (Function.swap T) g i := by
  classical
  unfold cut; simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro a _; by_cases h : T i a <;> simp [Function.swap, h, mul_comm]

private theorem transpose_pair (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A)
    (g x : A → B → ℝ) : ∑ i, ∑ j, g i j * cover p q x i j =
    ∑ i, ∑ j, x i j * reverseCover p q g i j := by
  have row (i : A) := transpose_cut (p i).lt (g i) (x i)
  have col := fun j => transpose_cut (q j).lt (fun i => g i j) (fun i => x i j)
  simp only [cover, reverseCover, mul_add, sum_add_distrib, row]
  have e : (∑ i, ∑ j, g i j * cut (q j).lt (fun k => x k j) i) =
      ∑ i, ∑ j, x i j * cut (Function.swap (q j).lt) (fun k => g k j) i := by
    rw [sum_comm, sum_congr rfl (fun j _ => col j), sum_comm]
  rw [e]; congr 2; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

private theorem split_cut {I : Type*} [Fintype I] (T : StrictTotalOrder I) (x : I → ℝ) (k : I) :
    cut T.lt x k + cut (Function.swap T.lt) x k + x k = ∑ i, x i := by
  classical
  conv_lhs => rhs; rw [← show (∑ i, if i = k then x i else 0) = x k by simp]
  unfold cut; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro i _
  by_cases eq : i = k
  · subst i; simp [Function.swap, T.irrefl]
  · rcases T.total eq with h | h
    · have no : ¬ T.lt k i := fun r => T.irrefl _ (T.trans h r)
      simp [Function.swap, eq, h, no]
    · have no : ¬ T.lt i k := fun r => T.irrefl _ (T.trans h r)
      simp [Function.swap, eq, h, no]

private theorem balance (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A)
    (x : A → B → ℝ) (i : A) (j : B) :
    (∑ k, x i k) + (∑ k, x k j) - reverseCover p q x i j = cover p q x i j := by
  unfold cover reverseCover
  linarith only [split_cut (p i) (x i) j, split_cut (q j) (fun k => x k j) i]

variable {p : A → StrictTotalOrder B} {q : B → StrictTotalOrder A} {x : A → B → ℝ}

/-- **Exact primal–dual gap as a sum of slack products.**
For finite sides and complete strict orders $p,q$, consider any real matrix $x$ and real
prices $a,b,g$. Dual cost minus primal mass equals the sum of four slack products: the row
and column prices times unused capacity, the pair multipliers times excess stability cover,
and the entries times excess dual cover. On feasible inputs all summands are nonnegative.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, p. 191, asks for the dual and a
complementary-slackness argument. This identity verifies the coefficients and signs directly. -/
theorem gap_identity (x : A → B → ℝ) (a : A → ℝ) (b : B → ℝ) (g : A → B → ℝ) :
    (∑ i, a i) + (∑ j, b j) - (∑ i, ∑ j, g i j) - (∑ i, ∑ j, x i j) =
    (∑ i, a i * (1 - ∑ j, x i j)) + (∑ j, b j * (1 - ∑ i, x i j)) +
    (∑ i, ∑ j, g i j * (cover p q x i j - 1)) +
    (∑ i, ∑ j, x i j * (a i + b j - reverseCover p q g i j - 1)) := by
  have cols : (∑ j, b j * ∑ i, x i j) = ∑ i, ∑ j, x i j * b j := by
    simp only [mul_sum]; rw [sum_comm]; simp only [mul_comm (b _)]
  simp only [mul_sub, mul_sum, mul_add, mul_one, sum_sub_distrib, sum_add_distrib]
  rw [transpose_pair p q g x]
  have row : (∑ i, ∑ j, a i * x i j) = ∑ i, ∑ j, x i j * a i := by simp only [mul_comm (a _)]
  simp only [mul_sum] at cols
  rw [cols, row]; ring

private theorem weak (hx : Feasible p q x) {a b g} (hd : Dual p q a b g) :
    (∑ i, ∑ j, x i j) ≤ (∑ i, a i) + (∑ j, b j) - ∑ i, ∑ j, g i j := by
  apply sub_nonneg.mp; rw [gap_identity (p := p) (q := q)]
  exact add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun i _ => mul_nonneg (hd.rows i)
    (sub_nonneg.mpr (hx.row i)))
    (sum_nonneg fun j _ => mul_nonneg (hd.cols j) (sub_nonneg.mpr (hx.col j))))
    (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hd.pairs i j)
      (sub_nonneg.mpr (hx.pair i j))))
    (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hx.nonneg i j)
      (sub_nonneg.mpr (hd.cost i j)))

/-- **Every feasible fractional assignment is optimal and gives optimal dual prices.**
On finite sides with complete strict lists, take any fractionally feasible $x$. Setting
row and column prices to the corresponding sums and pair prices to $x$ gives a feasible
dual of exactly the primal mass. No feasible primal has larger mass and no feasible dual
has smaller cost. This is objective optimality, not a claim that fractional entries are binary.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, p. 191, specifies these prices and
requests optimality for the relaxation. Feasibility and optimality are proved here. -/
theorem fractional_optimal (hx : Feasible p q x) :
    Dual p q (fun i => ∑ j, x i j) (fun j => ∑ i, x i j) x ∧
    (∀ y, Feasible p q y → (∑ i, ∑ j, y i j) ≤ ∑ i, ∑ j, x i j) ∧
    ∀ a b g, Dual p q a b g → (∑ i, ∑ j, x i j) ≤ (∑ i, a i) + (∑ j, b j) - ∑ i, ∑ j, g i j := by
  have d : Dual p q (fun i => ∑ j, x i j) (fun j => ∑ i, x i j) x :=
    ⟨fun i => sum_nonneg (fun j _ => hx.nonneg i j), fun j => sum_nonneg (fun i _ => hx.nonneg i j),
      hx.nonneg, fun i j => (balance p q x i j).symm ▸ hx.pair i j⟩
  refine ⟨d, fun y hy => ?_, fun _ _ _ hd => weak hx hd⟩
  have H := weak hy d
  rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset A))] at H
  simpa only [add_sub_cancel_right] using H

private noncomputable abbrev cell {I : Type*} (o : Option I) (j : I) : ℝ := by
  classical exact if o = some j then 1 else 0

private theorem cell_sum {I : Type*} [Fintype I] (o : Option I) : (∑ j, cell o j) ≤ 1 := by
  classical cases o <;> simp [cell]

open scoped Classical in
private theorem cell_cut {I : Type*} [Fintype I] (T : StrictTotalOrder I) (o : Option I) (j : I) :
    cut T.lt (cell o) j = (if (withSingleLast T).lt o (some j) then 1 else 0) := by
  classical
  cases o with
  | none => simp [cut, cell, withSingleLast]
  | some k =>
    change (∑ i, if T.lt i j then cell (some k) i else 0) = if T.lt k j then 1 else 0
    calc _ = ∑ i, if k = i then (if T.lt i j then (1 : ℝ) else 0) else 0 := by
           apply sum_congr rfl; intro i _; by_cases h : k = i <;> simp [cell, h]
         _ = _ := by simp

omit [Fintype A] [Fintype B] in
private theorem col_cell (μ : A ≃. B) (j : B) : (fun i => incidence μ i j) = cell (μ.symm j) := by
  classical funext i; simp [incidence, cell, μ.eq_some_iff]

private theorem beats {I : Type*} (T : StrictTotalOrder I) {u v : Option I} (ne : u ≠ v)
    (h : ¬ (withSingleLast T).lt u v) : (withSingleLast T).lt v u :=
  ((withSingleLast T).total ne).resolve_left h

private theorem rev {I : Type*} (T : StrictTotalOrder I) (u v : Option I) (hne : u ≠ v) :
    (withSingleLast T).lt u v ↔ ¬ (withSingleLast T).lt v u :=
  ⟨fun h r => (withSingleLast T).irrefl _ ((withSingleLast T).trans h r), beats T hne.symm⟩

private theorem ir {I : Type*} (T : StrictTotalOrder I) (o : Option I) :
    ¬ (withSingleLast T).lt none o := by cases o <;> exact id

private theorem pair_iff (μ : A ≃. B) (i : A) (j : B) :
    1 ≤ cover p q (incidence μ) i j ↔ ¬ ((withSingleLast (p i)).lt (some j) (μ i) ∧
      (withSingleLast (q j)).lt (some i) (μ.symm j)) := by
  classical
  unfold cover; rw [col_cell, show incidence μ i = cell (μ i) from rfl, cell_cut, cell_cut]
  unfold cell
  by_cases matched : μ i = some j
  · simp [matched, μ.eq_some_iff.mpr matched, (withSingleLast (p i)).irrefl,
      (withSingleLast (q j)).irrefl]
  · have ne : μ.symm j ≠ some i := fun e => matched (μ.eq_some_iff.mp e)
    simp only [ite_eq_right matched, zero_add]
    rw [rev (p i) (some j) _ (Ne.symm matched), rev (q j) (some i) _ (Ne.symm ne)]
    split_ifs <;> simp_all

/-- **Feasibility of the incidence matrix exactly tests stability.**
In a finite two-sided market with strict orders and every partner above singlehood, take any
partial one-to-one assignment $\mu$. Its incidence matrix is feasible precisely when $\mu$
is stable. A pair already assigned to each other satisfies its inequality by the unit entry;
an unassigned pair needs a strictly better current partner on at least one side.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, pp. 190–191, asks for correctness of the
binary formulation. The equivalence with partial-matching blocking is proved here. -/
theorem incidence_iff (μ : A ≃. B) : Feasible p q (incidence μ) ↔
    IsStableSingle (fun i => withSingleLast (p i)) (fun j => withSingleLast (q j)) μ := by
  classical
  constructor
  · intro h; exact ⟨fun i => ir (p i) (μ i), fun j => ir (q j) (μ.symm j),
      fun i j => (pair_iff μ i j).mp (h.pair i j)⟩
  · intro h
    refine ⟨fun i j => by unfold incidence; split <;> norm_num, fun i => cell_sum (μ i), ?_,
      fun i j => (pair_iff μ i j).mpr (h.2.2 i j)⟩
    intro j; rw [show (∑ i, incidence μ i j) = ∑ i, cell (μ.symm j) i from
      congrArg (fun f => ∑ i, f i) (col_cell μ j)]
    exact cell_sum _

private theorem unit_unique {I : Type*} [Fintype I] (z : I → ℝ) (pos : ∀ i, 0 ≤ z i)
    (cap : ∑ i, z i ≤ 1) {i j} (hi : z i = 1) (hj : z j = 1) : i = j := by
  classical
  by_contra ne
  have two : (∑ t ∈ ({i, j} : Finset I), z t) ≤ ∑ t, z t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => pos t)
  simp [ne, hi, hj] at two; linarith

private noncomputable def pick {I : Type*} (z : I → ℝ) : Option I := by
  classical exact if h : ∃ i, z i = 1 then some h.choose else none

private theorem pick_iff {I : Type*} [Fintype I] (z : I → ℝ) (pos : ∀ i, 0 ≤ z i)
    (cap : ∑ i, z i ≤ 1) (i : I) : pick z = some i ↔ z i = 1 := by
  classical
  unfold pick; split <;> rename_i h
  · exact ⟨fun e => Option.some_inj.mp e ▸ h.choose_spec,
      fun hi => congrArg some (unit_unique z pos cap h.choose_spec hi)⟩
  · simp only [reduceCtorEq, false_iff]; exact fun eq => h ⟨i, eq⟩

/-- **Binary feasible matrices are exactly the stable partial assignments.**
For strict complete lists on two finite sides, a real matrix satisfies the relaxed
constraints and has only zero–one entries if and only if it is the incidence matrix of a
unique stable partial bijection. No balance or nonemptiness assumption on the sides is
needed. This equivalence concerns binary solutions, not arbitrary fractional feasible ones.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, pp. 190–191, asks for correctness of
(10.1). The unique decoding, including unmatched rows and columns, is proved here. -/
theorem binary_iff : (Feasible p q x ∧ ∀ i j, x i j = 0 ∨ x i j = 1) ↔
    ∃! μ : A ≃. B,
      IsStableSingle (fun i => withSingleLast (p i)) (fun j => withSingleLast (q j)) μ ∧
      incidence μ = x := by
  classical
  constructor
  · rintro ⟨hx, binary⟩
    let μ : A ≃. B := ⟨fun i => pick (x i), fun j => pick (fun i => x i j), fun i j =>
      (pick_iff _ (fun i => hx.nonneg i j) (hx.col j) i).trans
        (pick_iff _ (hx.nonneg i) (hx.row i) j).symm⟩
    have decode (i : A) (j : B) : μ i = some j ↔ x i j = 1 := pick_iff _ (hx.nonneg i) (hx.row i) j
    have inc : incidence μ = x := by
      funext i j; unfold incidence; split <;> rename_i h
      · exact ((decode i j).mp h).symm
      · exact ((binary i j).resolve_right (fun one => h ((decode i j).mpr one))).symm
    refine ⟨μ, ⟨(incidence_iff μ).mp (inc ▸ hx), inc⟩, ?_⟩
    intro ν hv; apply PEquiv.ext; intro i
    have ident (j : B) : ν i = some j ↔ μ i = some j := by
      have eq := congrFun (congrFun hv.2 i) j
      rw [decode, ← eq]; by_cases h : ν i = some j <;> simp [incidence, h]
    cases n : ν i with
    | none => cases m : μ i with
              | none => rfl
              | some j => exact ((Option.some_ne_none j) (((ident j).mpr m).symm.trans n)).elim
    | some j => exact ((ident j).mp n).symm
  · rintro ⟨μ, ⟨stable, rfl⟩, _⟩
    exact ⟨(incidence_iff _).mpr stable, fun i j => by unfold incidence; split <;> simp⟩

/-- **Complementary slackness for the stated fractional certificate.**
Let $x$ be feasible for strict complete preferences in a finite market. Each positive row
or column sum is exactly one, and every positive entry has stability cover exactly one.
With row and column sums as prices and $g=x$, the transposed dual constraint is then also
tight at each positive entry. In particular every entry is at most one.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, p. 191, asks for complementary slackness
at these prices. The pointwise tightness conditions and redundant upper bound are proved here. -/
theorem tight_constraints (hx : Feasible p q x) :
    (∀ i j, x i j ≤ 1) ∧ (∀ i, 0 < ∑ j, x i j → ∑ j, x i j = 1) ∧
    (∀ j, 0 < ∑ i, x i j → ∑ i, x i j = 1) ∧ ∀ i j, 0 < x i j → cover p q x i j = 1 ∧
      (∑ k, x i k) + (∑ k, x k j) - reverseCover p q x i j = 1 := by
  let r i := ∑ j, x i j
  let c j := ∑ i, x i j
  let u i := r i * (1 - r i)
  let v j := c j * (1 - c j)
  let z i j := x i j * (cover p q x i j - 1)
  have u0 (i) : 0 ≤ u i :=
    mul_nonneg (sum_nonneg fun j _ => hx.nonneg i j) (sub_nonneg.mpr (hx.row i))
  have v0 (j) : 0 ≤ v j :=
    mul_nonneg (sum_nonneg fun i _ => hx.nonneg i j) (sub_nonneg.mpr (hx.col j))
  have z0 (i j) : 0 ≤ z i j := mul_nonneg (hx.nonneg i j) (sub_nonneg.mpr (hx.pair i j))
  have gap := gap_identity (p := p) (q := q) x r c x
  have bal (i j) : r i + c j - reverseCover p q x i j = cover p q x i j := balance ..
  simp only [bal] at gap
  have cost : ∑ j, c j = ∑ i, r i := sum_comm
  change (∑ i, r i) + (∑ j, c j) - (∑ i, r i) - (∑ i, r i) =
    (∑ i, u i) + (∑ j, v j) + (∑ i, ∑ j, z i j) + (∑ i, ∑ j, z i j) at gap
  rw [cost] at gap
  have su := sum_nonneg (s := univ) fun i _ => u0 i
  have sv := sum_nonneg (s := univ) fun j _ => v0 j
  have sz := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ => z0 i j
  have U := (sum_eq_zero_iff_of_nonneg (fun i _ => u0 i)).mp (by linarith : ∑ i, u i = 0)
  have V := (sum_eq_zero_iff_of_nonneg (fun j _ => v0 j)).mp (by linarith : ∑ j, v j = 0)
  have Z := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => z0 i j))).mp
    (by linarith : ∑ i, ∑ j, z i j = 0)
  refine ⟨fun i j => (single_le_sum (fun k _ => hx.nonneg i k) (mem_univ j)).trans (hx.row i),
    fun i hi => ?_, fun j hj => ?_, fun i j hij => ?_⟩
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp (U i (mem_univ _))).resolve_left hi.ne')).symm
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp (V j (mem_univ _))).resolve_left hj.ne')).symm
  · have e := (sum_eq_zero_iff_of_nonneg (fun k _ => z0 i k)).mp (Z i (mem_univ _)) j (mem_univ _)
    have t := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hij.ne')
    exact ⟨t, (balance ..).trans t⟩

/-- **The common optimum is the size of the smaller side.**
For any feasible fractional matrix on finite sides A and B with strict complete lists, the
sum of its entries is $\min(|A|,|B|)$. In particular every positive row or column has mass
one, and at least one entire side is saturated. This includes rectangular and empty markets;
it does not require an integrality theorem for extreme points of the relaxation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.1, p. 180, notes the stable assignment cardinality;
Exercise 10.12, p. 191, asks for optimality in the relaxation. The same total for every
feasible fractional point, even on unequal sides, is proved here. -/
theorem total_eq_min (hx : Feasible p q x) : (∑ i, ∑ j, x i j) =
    min (Fintype.card A : ℝ) (Fintype.card B : ℝ) := by
  classical
  have row (i : A) : 0 ≤ ∑ j, x i j := sum_nonneg fun j _ => hx.nonneg i j
  have col (j : B) : 0 ≤ ∑ i, x i j := sum_nonneg fun i _ => hx.nonneg i j
  have capA : (∑ i, ∑ j, x i j) ≤ (Fintype.card A : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => hx.row i)
  have capB : (∑ i, ∑ j, x i j) ≤ (Fintype.card B : ℝ) := by
    rw [sum_comm]; simpa using sum_le_sum (s := univ) (fun j _ => hx.col j)
  apply le_antisymm (le_min capA capB)
  by_cases full : ∀ i, (∑ j, x i j) = 1
  · simp [full]
  · push Not at full; obtain ⟨i, h⟩ := full
    have zero : (∑ j, x i j) = 0 := le_antisymm
      (not_lt.mp fun pos => h ((tight_constraints hx).2.1 i pos)) (row i)
    have allCols (j : B) : (∑ k, x k j) = 1 := by
      apply (tight_constraints hx).2.2.1
      have nonneg : 0 ≤ reverseCover p q x i j := by
        unfold reverseCover cut
        apply add_nonneg (add_nonneg (hx.nonneg i j) (sum_nonneg ?_)) (sum_nonneg ?_) <;>
          intro k _ <;> split <;> first | apply hx.nonneg | exact le_rfl
      linarith only [balance p q x i j, hx.pair i j, zero, nonneg]
    rw [sum_comm]; simp [allCols]

/-- **In a balanced market the decoded binary assignment covers both sides.**
For finite sides of equal size with complete strict lists, every feasible zero–one matrix
is the incidence of a stable partial assignment with no unmatched participant on either
side. The empty balanced market is included.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.1, p. 180, notes the stable matching size; Exercise
10.12, pp. 190–191, asks for the binary formulation. Balanced coverage is proved here. -/
theorem balanced_perfect (same : Fintype.card A = Fintype.card B) (hx : Feasible p q x)
    (bin : ∀ i j, x i j = 0 ∨ x i j = 1) : ∃ μ : A ≃. B, incidence μ = x ∧
      IsStableSingle (fun i => withSingleLast (p i)) (fun j => withSingleLast (q j)) μ ∧
      (∀ i, (μ i).isSome) ∧ ∀ j, (μ.symm j).isSome := by
  obtain ⟨μ, ⟨hs, inc⟩, _⟩ := binary_iff.mp ⟨hx, bin⟩
  have L := fun i => isCompleteList_withSingleLast (p i)
  have R := fun j => isCompleteList_withSingleLast (q j)
  exact ⟨μ, inc, hs, isSome_of_isStableSingle_of_isCompleteList same L R hs,
    isSome_symm_of_isStableSingle_of_isCompleteList same L R hs⟩

end MathlibExt.GameTheory.Matching.StablePairProgram
