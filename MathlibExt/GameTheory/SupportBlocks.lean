/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SupportEnumeration
public import Mathlib.Data.Matrix.Mul
import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Separable linear feasibility certificates for bimatrix supports

For a guessed pair of supports the two linear systems have disjoint unknowns. The first just
makes the selected rows optimal; the second does the same for the columns. A positive weight
floor distinguishes an exact support from a candidate support containing unused actions.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Lemma 4.3.7, p. 84, characterizes equilibrium by pure
best responses on the positive supports. Exercise 4.12, p. 96, asks for an exponential-time
method using linear programs. The explicit pair of level-free matrices, their product
representation and the exact-support rational certificates are derived here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SupportBlocks

open Convexity LemkeHowsonWanted SupportEnumeration
open scoped Matrix

variable {K M N : Type*} [Ring K]
variable [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- **One probability block for a guessed pair of bimatrix supports.**
For a ring $K$ (no order or division is assumed), a payoff table $A$ over $K$ with rows $M$,
columns $N$, selected rows $I$, allowed columns $J$, and floor $r \in K$, return the coefficient
matrix and bounds of inequalities on a nonnegative column lottery $y$. Two rows impose unit mass.
Coordinate rows force zero off $J$ and $y_j\ge r$ on $J$. For each selected row $i$ and
challenger $k$, a row bounds $(A_k-A_i)y$ by zero. Unused comparison rows are zero. A zero floor
permits unused allowed actions; a positive floor does not. The construction uses no division by
payoff differences and no unsigned payoff variables.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Lemma 4.3.7, p. 84, gives the common-best-payoff condition; Exercise 4.12,
p. 96, asks for an LP method. The concrete matrix, coordinate floors and redundant zero rows
are the encoding defined here, not a printed LP. -/
def block (A : M → N → K) (I : Finset M) (J : Finset N) (r : K) :
    Matrix (Bool ⊕ N ⊕ M × M) N K × ((Bool ⊕ N ⊕ M × M) → K) :=
  (Matrix.of fun h j => match h with
    | .inl b => if b then 1 else -1
    | .inr (.inl k) => if j = k then (if k ∈ J then -1 else 1) else 0
    | .inr (.inr (i, k)) => if i ∈ I then A k j - A i j else 0,
   fun h => match h with
    | .inl b => if b then 1 else -1
    | .inr (.inl k) => if k ∈ J then -r else 0
    | .inr (.inr _) => 0)

variable [PartialOrder K]

/-- **Feasible weights for a support block.**
For a payoff array over a partially ordered ring $K$, a selected set of own actions, an allowed
set of opponent actions and a weight floor, a nonnegative weight vector must satisfy every matrix
inequality of the corresponding block. The vector is for the opponent alone; it has total mass
one, and the selected own actions all weakly outperform every challenger. Ties are permitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.12, p. 96, asks to use linear programming with Lemma 4.3.7, p. 84.
This separate-block feasibility predicate and the optional mass floor are defined here. -/
def Fits (A : M → N → K) (I : Finset M) (J : Finset N) (r : K) (y : N → K) : Prop :=
  0 ≤ y ∧ (block A I J r).1 *ᵥ y ≤ (block A I J r).2

variable [IsOrderedRing K]

private def val (A : M → N → K) (y : N → K) (i : M) := ∑ j, A i j * y j

omit [Fintype M] in
private theorem spec (A : M → N → K) (I : Finset M) (J : Finset N) (r : K) (y : N → K) :
    Fits A I J r y ↔ (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧ (∀ j ∉ J, y j = 0) ∧
      (∀ j ∈ J, r ≤ y j) ∧ ∀ i ∈ I, ∀ k, val A y k ≤ val A y i := by
  have cmp (i k : M) (hi : i ∈ I) : ((block A I J r).1 *ᵥ y) (.inr (.inr (i, k))) =
      val A y k - val A y i := by simp [block, Matrix.mulVec, dotProduct, hi, sub_mul, val]
  have coord (k : N) : ((block A I J r).1 *ᵥ y) (.inr (.inl k)) =
      (if k ∈ J then -1 else 1) * y k := by
    simp [block, Matrix.mulVec, dotProduct, ite_mul]
  constructor
  · rintro ⟨hy, h⟩
    have h₁ : ∑ j, y j ≤ 1 := by simpa [block, Matrix.mulVec, dotProduct] using h (.inl true)
    have h₂ : 1 ≤ ∑ j, y j := by simpa [block, Matrix.mulVec, dotProduct] using h (.inl false)
    refine ⟨hy, le_antisymm h₁ h₂, ?_, ?_, ?_⟩
    · intro k hk; have e := h (.inr (.inl k)); rw [coord] at e
      exact le_antisymm (by simpa [block, hk] using e) (hy k)
    · intro k hk; have e := h (.inr (.inl k)); rw [coord] at e; simpa [block, hk] using e
    · intro i hi k; have e := h (.inr (.inr (i, k))); rw [cmp i k hi] at e
      exact sub_nonpos.mp e
  · rintro ⟨hy, hs, hz, hf, hm⟩; refine ⟨hy, ?_⟩
    rintro (b | k | ⟨i, k⟩)
    · cases b <;> simp [block, Matrix.mulVec, dotProduct, hs]
    · rw [coord]; by_cases hk : k ∈ J
      · simpa [block, hk] using hf k hk
      · simp [block, hk, hz k hk]
    · by_cases hi : i ∈ I
      · rw [cmp i k hi]; exact sub_nonpos.mpr (hm i hi k)
      · simp [block, Matrix.mulVec, dotProduct, hi]

private theorem pair_nash (A B : M → N → ℝ) (I : Finset M) (J : Finset N) (x : StdSimplex ℝ M)
    (y : StdSimplex ℝ N) {r : ℝ} (hx : Fits (Function.swap B) J I r x.weights)
    (hy : Fits A I J r y.weights) : IsBimatrixNash A B x y := by
  obtain ⟨_, _, zx, _, mx⟩ := (spec ..).mp hx
  obtain ⟨_, _, zy, _, my⟩ := (spec ..).mp hy
  rw [isBimatrixNash_iff]; constructor
  · intro i hi; have hI : i ∈ I := by by_contra hn; exact hi (zx i hn)
    simpa [bestResponses₁, val] using my i hI
  · intro j hj; have hJ : j ∈ J := by by_contra hn; exact hj (zy j hn)
    simpa [bestResponses₂, val, Function.swap, mul_comm] using mx j hJ

private theorem own_blocks (A B : M → N → ℝ) (x : StdSimplex ℝ M) (y : StdSimplex ℝ N)
    (hn : IsBimatrixNash A B x y) {r : ℝ} (hx : ∀ i ∈ x.weights.support, r ≤ x.weights i)
    (hy : ∀ j ∈ y.weights.support, r ≤ y.weights j) :
    Fits (Function.swap B) y.weights.support x.weights.support r x.weights ∧
    Fits A x.weights.support y.weights.support r y.weights := by
  obtain ⟨h₁, h₂⟩ := (isBimatrixNash_iff A B x y).mp hn
  constructor
  · refine (spec ..).mpr ⟨x.nonneg, x.total_of_fintype,
      fun i hi => Finsupp.notMem_support_iff.mp hi,
      hx, fun j hj => ?_⟩
    simpa [bestResponses₂, val, Function.swap, mul_comm] using h₂ j (Finsupp.mem_support_iff.mp hj)
  · refine (spec ..).mpr ⟨y.nonneg, y.total_of_fintype,
      fun j hj => Finsupp.notMem_support_iff.mp hj,
      hy, fun i hi => ?_⟩
    simpa [bestResponses₁, val] using h₁ i (Finsupp.mem_support_iff.mp hi)

/-- **The equilibrium set as a finite union of products of two linear polytopes.**
For real $m$ by $n$ payoff matrices $A,B$, a pair of independent lotteries is Nash exactly
when it belongs to some product indexed by the enumerated nonempty pairs $(I, J)$. The row
lottery must satisfy the block for $B$ transposed with labels $(J,I)$, the column lottery the
block for $A$ with $(I, J)$, both at floor zero. Within each product the constraints separate:
any feasible row weights can be paired with any feasible column weights. The factors are
bounded by their probability simplex. The label sets need not have equal size, and a labeled
action may have weight zero. Unlabeled best responses are not excluded.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Lemma 4.3.7, p. 84, gives the support condition; Exercise 4.12, p. 96, asks
for an exponential-time LP method. This finite product-union with explicit level-free blocks
is proved here; no pivot rule or running-time bound for an LP solver is asserted. -/
theorem nash_set_eq_union {m n : ℕ} (A B : Fin m → Fin n → ℝ) :
    {z : StdSimplex ℝ (Fin m) × StdSimplex ℝ (Fin n) | IsBimatrixNash A B z.1 z.2} =
      ⋃ P ∈ (supportPairs m n).toFinset,
        {x : StdSimplex ℝ (Fin m) | Fits (Function.swap B) P.2 P.1 0 x.weights} ×ˢ
        {y : StdSimplex ℝ (Fin n) | Fits A P.1 P.2 0 y.weights} := by
  ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset, Set.mem_prod]
  constructor
  · intro h; refine ⟨(x.weights.support, y.weights.support), ?_, ?_⟩
    · exact mem_supportPairs.mpr ⟨x.support_weights_nonempty, y.support_weights_nonempty⟩
    · exact own_blocks A B x y h (fun i _ => x.nonneg i) (fun j _ => y.nonneg j)
  · rintro ⟨⟨I, J⟩, _, hx, hy⟩; exact pair_nash A B I J x y hx hy

omit [Fintype M] [Fintype N] in
private theorem cast_block (A : M → N → ℚ) (I : Finset M) (J : Finset N) (r : ℚ) :
    (block A I J r).1.map ((↑) : ℚ → ℝ) = (block (realMatrix A) I J (r : ℝ)).1 ∧
    (fun h => ((block A I J r).2 h : ℝ)) = (block (realMatrix A) I J (r : ℝ)).2 := by
  constructor
  · ext h j; rcases h with b | k | ⟨i, k⟩
    · cases b <;> simp [block]
    · by_cases e : j = k <;> by_cases h : k ∈ J <;> simp [block, e, h]
    · by_cases h : i ∈ I <;> simp [block, h, realMatrix]
  · funext h; rcases h with b | k | ⟨i, k⟩
    · cases b <;> simp [block]
    · by_cases h : k ∈ J <;> simp [block, h]
    · simp [block]

omit [Fintype M] in
private theorem fits_cast {A : M → N → ℚ} {I : Finset M} {J : Finset N} {r : ℚ} {z : N → ℚ}
    (h : Fits A I J r z) : Fits (realMatrix A) I J (r : ℝ) (fun j => (z j : ℝ)) := by
  obtain ⟨mat, rhs⟩ := cast_block A I J r
  refine ⟨fun j => Rat.cast_nonneg.mpr (h.1 j), ?_⟩
  rw [← mat, ← rhs]; intro k
  exact ((Rat.castHom ℝ).map_mulVec (block A I J r).1 z k).symm.trans_le (Rat.cast_le.mpr (h.2 k))

omit [Fintype M] in
private theorem rational_point [Finite M] {A : M → N → ℚ} {I : Finset M} {J : Finset N}
    {r : ℚ} {z : N → ℝ}
    (h : Fits (realMatrix A) I J (r : ℝ) z) : ∃ w, Fits A I J r w := by
  obtain ⟨mat, rhs⟩ := cast_block A I J r
  have le := h.2; rw [← mat, ← rhs] at le
  obtain ⟨w, hw, hle⟩ := MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_le
    (block A I J r).1 (block A I J r).2 h.1 le
  exact ⟨w, hw, hle⟩

/-- **Executable two-block checker for rational equilibrium weights.**
Given rational row and column tables $A,B$, guessed labels $I,J$, a rational floor $r$ and
rational weight vectors $x,y$, check the column-player payoff block on $x$ using $B$ transposed
and the row-player payoff block on $y$ using $A$. Each test uses only finite rational sums,
inequalities and membership tests. Acceptance certifies a pair, not a proof that an unaccepted
label pair is infeasible. At $r>0$ every label actually receives positive probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.12, p. 96, asks for an LP search using Lemma 4.3.7, p. 84. This
rational certificate checker with two separate blocks and a support floor is constructed here. -/
def check (A B : M → N → ℚ) (I : Finset M) (J : Finset N) (r : ℚ) (x : M → ℚ) (y : N → ℚ) : Bool :=
  let C := block (Function.swap B) J I r
  let D := block A I J r
  decide (((∀ i, 0 ≤ x i) ∧ (∀ k, (C.1 *ᵥ x) k ≤ C.2 k)) ∧
    (∀ j, 0 ≤ y j) ∧ (∀ k, (D.1 *ᵥ y) k ≤ D.2 k))

private theorem check_iff (A B : M → N → ℚ) (I : Finset M) (J : Finset N) (r : ℚ)
    (x : M → ℚ) (y : N → ℚ) : check A B I J r x y = true ↔
      Fits (Function.swap B) J I r x ∧ Fits A I J r y := by
  simp only [check, decide_eq_true_eq]; rfl

private theorem floor_exists {P : Type*} (x : StdSimplex ℝ P) :
    ∃ r : ℚ, 0 < r ∧ ∀ i ∈ x.weights.support, (r : ℝ) ≤ x.weights i := by
  obtain ⟨k, hk, hmin⟩ := x.weights.support.exists_min_image (fun i => x.weights i)
    x.support_weights_nonempty
  have pos := lt_of_le_of_ne (x.nonneg k) (Ne.symm (Finsupp.mem_support_iff.mp hk))
  obtain ⟨r, hr, h⟩ := exists_rat_btwn pos
  exact ⟨r, Rat.cast_pos.mp hr, fun i hi => h.le.trans (hmin i hi)⟩

private theorem make_simplex {P Q : Type*} [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {C : P → Q → ℝ} {I : Finset P} {J : Finset Q} {r : ℝ} {w : Q → ℝ} (hr : 0 < r)
    (hw : Fits C I J r w) : ∃ x : StdSimplex ℝ Q, ⇑x.weights = w ∧ x.weights.support = J := by
  obtain ⟨hn, hs, hz, hf, _⟩ := (spec ..).mp hw
  let x := StdSimplex.ofWeights w hn hs
  have eq (j : Q) : x.weights j = w j := StdSimplex.ofWeights_weights ..
  refine ⟨x, funext eq, ?_⟩; ext j; rw [Finsupp.mem_support_iff, eq]
  exact ⟨fun h => by_contra fun nj => h (hz j nj), fun hj => (hr.trans_le (hf j hj)).ne'⟩

/-- **A positive-floor certificate yields a Nash pair with exactly the advertised supports.**
For finite rational bimatrix data, suppose the two-block checker accepts rational vectors
$x,y$ at one strictly positive rational floor on the guessed row and column labels $I,J$.
Their real casts are then the actual probability coordinates of a Nash pair with positive
supports exactly $I,J$. A pure action outside a label set may also be optimal. Neither equal
support sizes nor strict preferences between all pure actions are required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Lemma 4.3.7, p. 84, allows weak inequalities outside the positive support;
Exercise 4.12, p. 96, asks to use LPs. The cast of accepted rational vectors and exact-support
soundness of this positive-floor checker are proved here. -/
theorem certificate_sound (A B : M → N → ℚ) (I : Finset M) (J : Finset N) {r : ℚ} (hr : 0 < r)
    (x : M → ℚ) (y : N → ℚ) (h : check A B I J r x y = true) :
    ∃ (σ : StdSimplex ℝ M) (τ : StdSimplex ℝ N), ⇑σ.weights = (fun i => (x i : ℝ)) ∧
      ⇑τ.weights = (fun j => (y j : ℝ)) ∧ σ.weights.support = I ∧ τ.weights.support = J ∧
      IsBimatrixNash (realMatrix A) (realMatrix B) σ τ := by
  obtain ⟨hx, hy⟩ := (check_iff ..).mp h
  have X := fits_cast hx; have Y := fits_cast hy; have hr' := (Rat.cast_pos (K := ℝ)).mpr hr
  obtain ⟨σ, hs, si⟩ := make_simplex hr' X; obtain ⟨τ, ht, tj⟩ := make_simplex hr' Y
  refine ⟨σ, τ, hs, ht, si, tj, pair_nash _ _ I J σ τ (r := (r : ℝ)) ?_ ?_⟩
  · rw [hs]; exact X
  · rw [ht]; exact Y

/-- **Real support feasibility is equivalent to an exact rational certificate.**
For rational payoff matrices and finite action sets, prescribed row and column labels $I,J$
occur as the actual positive supports of some real Nash equilibrium exactly when two rational
weight vectors pass the checker at some positive rational floor $r$. The rational point need
not equal a preassigned irrational equilibrium. With floor zero alone, feasibility of a
closed block does not certify that every labeled action is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.12, p. 96, asks for an LP method based on Lemma 4.3.7, p. 84.
The rational certificate equivalence preserving both exact supports, including degenerate
instances, is proved here; a particular LP solver or witness bit-size bound is not claimed. -/
theorem exact_support_iff (A B : M → N → ℚ) (I : Finset M) (J : Finset N) :
    (∃ (σ : StdSimplex ℝ M) (τ : StdSimplex ℝ N), σ.weights.support = I ∧ τ.weights.support = J ∧
      IsBimatrixNash (realMatrix A) (realMatrix B) σ τ) ↔
    ∃ r : ℚ, 0 < r ∧ ∃ x y, check A B I J r x y = true := by
  constructor
  · rintro ⟨σ, τ, rfl, rfl, hn⟩
    obtain ⟨a, ha, ax⟩ := floor_exists σ; obtain ⟨b, hb, by'⟩ := floor_exists τ
    let r := min a b
    have h₁ : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast min_le_left a b
    have h₂ : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast min_le_right a b
    obtain ⟨X, Y⟩ := own_blocks _ _ σ τ hn (fun i hi => h₁.trans (ax i hi))
      (fun j hj => h₂.trans (by' j hj))
    obtain ⟨x, hx⟩ := rational_point (A := Function.swap B) X
    obtain ⟨y, hy⟩ := rational_point (A := A) Y
    exact ⟨r, lt_min ha hb, x, y, (check_iff ..).mpr ⟨hx, hy⟩⟩
  · rintro ⟨r, hr, x, y, h⟩
    obtain ⟨σ, τ, _, _, hi, hj, hn⟩ := certificate_sound A B I J hr x y h
    exact ⟨σ, τ, hi, hj, hn⟩

/-- **Finite list of paired probability feasibility programs.**
From rational $m$ by $n$ payoff tables, enumerate every pair of nonempty candidate labels
$I,J$ without comparing their sizes. Emit the coefficient matrix and right-hand side for each
of the two independent nonnegative-vector problems, both at floor zero: first for row weights
using the transposed column payoff, then for column weights using the row payoff. No linear
program is solved while generating this list.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.12, p. 96, asks for an LP-based algorithm using Lemma 4.3.7,
p. 84. This finite generator of rational matrix pairs reuses the support list and implements
its two level-free programs here. -/
def queries {m n : ℕ} (A B : Fin m → Fin n → ℚ) :=
  (supportPairs m n).map fun P =>
    (block (Function.swap B) P.2 P.1 0, block A P.1 P.2 0)

/-- **Size and completeness of the emitted rational LP list.**
For a rational $m$ by $n$ bimatrix game the generator emits $(2^m-1)(2^n-1)$ pairs of systems,
counted with multiplicity even if different labels give identical matrices. For any real row
and column lotteries, Nash equilibrium is equivalent to satisfying both inequalities of one
pair in the list, entrywise after casting its rational matrix and bounds to the reals. Each
system has nonnegative unknowns; no unchecked optimality levels are needed. This count is
of pairs, not of arithmetic operations of an LP solver.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.12, p. 96, requests the LP method using the support criterion on
p. 84. The exact list-length and correctness statement for the coefficient generator is proved
here using the existing enumeration of nonempty subsets. -/
theorem emitted_iff {m n : ℕ} (A B : Fin m → Fin n → ℚ) (x : StdSimplex ℝ (Fin m))
    (y : StdSimplex ℝ (Fin n)) : (queries A B).length = (2 ^ m - 1) * (2 ^ n - 1) ∧
    (IsBimatrixNash (realMatrix A) (realMatrix B) x y ↔ ∃ p ∈ queries A B,
      (p.1.1.map ((↑) : ℚ → ℝ)) *ᵥ (⇑x.weights) ≤ (fun k => (p.1.2 k : ℝ)) ∧
      (p.2.1.map ((↑) : ℚ → ℝ)) *ᵥ (⇑y.weights) ≤ (fun k => (p.2.2 k : ℝ))) := by
  refine ⟨by simpa [queries] using (length_supportPairs (m := m) (n := n)), ?_⟩
  have block_test {P Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq P]
      (C : P → Q → ℚ) (I : Finset P) (J : Finset Q) (z : StdSimplex ℝ Q) :
      ((block C I J 0).1.map ((↑) : ℚ → ℝ)) *ᵥ (⇑z.weights) ≤
      (fun k => ((block C I J 0).2 k : ℝ)) ↔ Fits (realMatrix C) I J 0 z.weights := by
    obtain ⟨mat, rhs⟩ := cast_block C I J 0
    rw [mat, rhs]; simp only [Rat.cast_zero, Fits]; exact ⟨fun h => ⟨z.nonneg, h⟩, And.right⟩
  constructor
  · intro h
    let I := x.weights.support; let J := y.weights.support
    have mem : (I, J) ∈ supportPairs m n :=
      mem_supportPairs.mpr ⟨x.support_weights_nonempty, y.support_weights_nonempty⟩
    obtain ⟨hx, hy⟩ := own_blocks _ _ x y h (fun i _ => x.nonneg i) (fun j _ => y.nonneg j)
    refine ⟨_, List.mem_map.mpr ⟨(I, J), mem, rfl⟩, ?_, ?_⟩
    · exact (block_test _ J I x).mpr hx
    · exact (block_test _ I J y).mpr hy
  · rintro ⟨p, h, hx, hy⟩; obtain ⟨⟨I, J⟩, _, rfl⟩ := List.mem_map.mp h
    exact pair_nash _ _ I J x y ((block_test _ J I x).mp hx) ((block_test _ I J y).mp hy)

end MathlibExt.GameTheory.SupportBlocks
