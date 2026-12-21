/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Recovering a permanent from a random affine line

The estimator takes a direction and a list of distinct nonzero field elements. It uses one
oracle value at each listed parameter and applies the Lagrange weights at zero directly. All
queries share one random direction; only the marginal distribution of each query is used.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
January 2007 web draft, Theorem 8.30 (Lipton), printed p. 168 (p. 8.22),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace Matrix.PermanentInterpolation

open Finset Polynomial
open scoped Polynomial

universe u

variable {F : Type u} [Field F] {n : ℕ}
private abbrev Mat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F

private noncomputable def restriction (A R : Mat n F) : F[X] :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, (C (A (σ i) i) + X * C (R (σ i) i))

private theorem restriction_eval (A R : Mat n F) (t : F) :
    (restriction A R).eval t = (A + t • R).permanent := by
  simp only [restriction, Matrix.permanent, eval_finsetSum, eval_prod, eval_add, eval_mul, eval_C,
    eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private theorem restriction_degree (A R : Mat n F) : (restriction A R).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, 1 := by
      apply sum_le_sum; intro i _
      apply natDegree_add_le_of_degree_le (by simp)
      exact (natDegree_mul_le ..).trans (by simp)
    _ = _ := by simp

/-- **Permanent estimator with one oracle query per interpolation node.**
Fix a target $n$-by-$n$ matrix $A$ and a direction $R$ over a field $F$. Given $n+1$ distinct
nonzero field elements $t_i$ and an oracle $O$ from matrices to $F$, the estimate is the sum
of $O(A+t_iR)$ times the $i$th Lagrange weight at zero, for all $i$. The weights depend only on
the nodes. No call to the oracle at $A$ is required as a separate query.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Appendix 8.A, Theorem 8.30 (Lipton), p. 168,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book interpolates the permanent on a random line over a finite field of size greater than
$3n$ with an oracle of error at most $1/(3n)$, giving high-probability recovery. The explicit
weights at zero with $n+1$ distinct nonzero field elements, without a characteristic
restriction, are defined here. -/
@[expose] def estimate (t : Fin (n + 1) ↪ Fˣ) (O : Matrix (Fin n) (Fin n) F → F)
    (A R : Matrix (Fin n) (Fin n) F) : F :=
  ∑ i, O (A + (t i : F) • R) * ∏ j ∈ (univ.erase i), ((t i : F) - t j)⁻¹ * (-(t j : F))

/-- **Recovery when each sampled value is correct.**
Let $A,R$ be $n$-by-$n$ matrices over a field and $t_i$ be $n+1$ pairwise distinct nonzero
field elements. If $O(A+t_iR)$ equals the permanent at every listed matrix, interpolation at
zero returns the permanent of $A$. This is valid even when the characteristic is less than $n$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Appendix 8.A, Theorem 8.30 (Lipton), p. 168,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book interpolates the permanent on a random line over a finite field of size greater than
$3n$ with an oracle of error at most $1/(3n)$, giving high-probability recovery. The exact
conditional identity for arbitrary fields and prescribed nonzero nodes is proved here. -/
theorem estimate_eq (t : Fin (n + 1) ↪ Fˣ) (O : Matrix (Fin n) (Fin n) F → F)
    (A R : Matrix (Fin n) (Fin n) F)
    (h : ∀ i, O (A + (t i : F) • R) = (A + (t i : F) • R).permanent) :
    estimate t O A R = A.permanent := by
  let v (i : Fin (n + 1)) := (t i : F)
  let y (i : Fin (n + 1)) := O (A + v i • R)
  have hdeg : (restriction A R).degree < ↑(univ : Finset (Fin (n + 1))).card := by
    simp only [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt <| WithBot.coe_lt_coe.mpr <|
      Nat.lt_succ_of_le (restriction_degree A R)
  have he := Lagrange.eq_interpolate_of_eval_eq y (Units.val_injective.comp t.injective).injOn
    hdeg (fun i _ ↦ (restriction_eval A R (v i)).trans (h i).symm)
  have h₀ := congrArg (Polynomial.eval (0 : F)) he.symm
  simpa [estimate, restriction_eval, Lagrange.interpolate_apply, Lagrange.basis,
    Lagrange.basisDivisor, eval_finsetSum, eval_prod, v, y] using h₀

private theorem query_density [Fintype F] [DecidableEq F] (bad : Finset (Mat n F))
    (A : Mat n F) (t : Fˣ) :
    (univ.filter fun R : Mat n F ↦ A + (t : F) • R ∈ bad).dens = bad.dens := by
  let e : Mat n F ≃ Mat n F := (Equiv.smulRight t.ne_zero).trans (Equiv.addLeft A)
  have hc := Finset.card_equiv (s := univ.filter fun R : Mat n F ↦ A + (t : F) • R ∈ bad)
    (t := bad) e (fun R ↦ by simp [e, Equiv.smulRight])
  simp only [dens_eq_card_div_card, hc]

/-- **Worst-case recovery with an average-case permanent oracle.**
Over a finite field $F$, fix any $n$-by-$n$ target $A$, any oracle $O$, and $n+1$ distinct
nonzero nodes. If $O$ disagrees with the permanent on a fraction $\delta$ of all matrices,
then the fraction of uniform directions $R$ for which the interpolated answer at $A$ is
incorrect is at most $(n+1)\delta$. Independence of the queries is not assumed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Appendix 8.A, Theorem 8.30 (Lipton), p. 168,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book interpolates the permanent on a random line over a finite field of size greater than
$3n$ with an oracle of error at most $1/(3n)$, giving high-probability recovery. The bound
$(n+1)\delta$ for general error rate $\delta$ and a prescribed set of distinct nodes is proved
here; the source estimates the success approximately at its chosen noise level. -/
theorem failure_density_le [Fintype F] [DecidableEq F] (t : Fin (n + 1) ↪ Fˣ)
    (O : Matrix (Fin n) (Fin n) F → F) (A : Matrix (Fin n) (Fin n) F) :
    (univ.filter fun R ↦ estimate t O A R ≠ A.permanent).dens ≤
      (n + 1 : ℚ≥0) * (univ.filter fun M ↦ O M ≠ M.permanent).dens := by
  classical
  let bad := univ.filter fun M ↦ O M ≠ M.permanent
  let E (i : Fin (n + 1)) := univ.filter fun R : Mat n F ↦ A + (t i : F) • R ∈ bad
  have hsub : (univ.filter fun R ↦ estimate t O A R ≠ A.permanent) ⊆ univ.biUnion E := by
    intro R hR
    by_contra hnot
    apply (mem_filter.mp hR).2
    apply estimate_eq
    intro i
    by_contra! hi
    exact hnot (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
      ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩)
  calc
    _ ≤ _ := (dens_le_dens hsub).trans dens_biUnion_le
    _ = _ := by
      have he (i : Fin (n + 1)) : (E i).dens = bad.dens := query_density bad A (t i)
      simp [he, bad]

/-- **A uniform success margin above one half.**
Let $n\ge3$ and let the finite field $F$ have more than $3n$ elements. If the fraction of
$n$-by-$n$ matrices on which an oracle $O$ returns a wrong permanent is at most $1/(3n)$,
there exist $n+1$ fixed distinct nonzero query nodes such that, for every target $A$, at most
$4/9$ of the uniformly chosen directions produce a wrong answer. Thus one trial succeeds with
probability at least $5/9$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Appendix 8.A, Theorem 8.30 (Lipton), p. 168,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book interpolates the permanent on a random line over a finite field of size greater than
$3n$ with an oracle of error at most $1/(3n)$, giving high-probability recovery. The
finite-size guarantee $5/9$ for every $n\ge3$ is proved here; it is not the approximate
one-trial value in the text. -/
theorem exists_nodes_failure_le_four_ninths [Fintype F] [DecidableEq F] (hn : 3 ≤ n)
    (hq : 3 * n < Fintype.card F) (O : Matrix (Fin n) (Fin n) F → F)
    (hO : (univ.filter fun M ↦ O M ≠ M.permanent).dens ≤ 1 / (3 * (n : ℚ≥0))) :
    ∃ t : Fin (n + 1) ↪ Fˣ, ∀ A,
      (univ.filter fun R ↦ estimate t O A R ≠ A.permanent).dens ≤ 4 / 9 := by
  obtain ⟨t⟩ : Nonempty (Fin (n + 1) ↪ Fˣ) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_units]; omega)
  refine ⟨t, fun A ↦ (failure_density_le t O A).trans ?_⟩
  calc
    _ ≤ (n + 1 : ℚ≥0) * (1 / (3 * n)) := mul_le_mul_of_nonneg_left hO (by positivity)
    _ ≤ _ := by
      have hn' : (3 : ℚ≥0) ≤ n := by exact_mod_cast hn
      have hp : (0 : ℚ≥0) < n := by positivity
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (n + 1) * 9 ≤ 4 * (3 * n) by omega)


private def tripleVote [DecidableEq F] (a b c : F) : F := if a = b then a else c

private theorem productDensity {X Y : Type*} [Fintype X] [Fintype Y] (s : Finset X) (t : Finset Y) :
      (s ×ˢ t).dens = s.dens * t.dens := by simp [dens, div_mul_div_comm]

private theorem threeUnion {X : Type*} [Fintype X] [DecidableEq X] (u v w : Finset X) :
      (u ∪ v ∪ w).dens ≤ u.dens + v.dens + w.dens :=
    (dens_union_le (u ∪ v) w).trans (add_le_add (dens_union_le u v) le_rfl)

omit [Field F] in
private theorem vote_error {Z : Type*} [Fintype Z] [Nonempty Z] [DecidableEq F] (g : Z → F)
    (y : F) (hp : (univ.filter fun z => g z ≠ y).dens ≤ 4 / 9) :
    (univ.filter fun z : Z × Z × Z => tripleVote (g z.1) (g z.2.1) (g z.2.2) ≠ y).dens ≤
      (univ.filter fun z => g z ≠ y).dens * (76/81) := by
  classical
  let B := univ.filter fun z => g z ≠ y
  let G := univ.filter fun z => g z = y
  let E := univ.filter fun z : Z × Z × Z => tripleVote (g z.1) (g z.2.1) (g z.2.2) ≠ y
  have cover : E ⊆ B ×ˢ (B ×ˢ univ) ∪ B ×ˢ (G ×ˢ B) ∪ G ×ˢ (B ×ˢ B) := by
    rintro ⟨i,j,k⟩ h
    have bad := (Finset.mem_filter.mp h).2
    change tripleVote (g i) (g j) (g k) ≠ y at bad
    simp only [B, G, mem_union, mem_product, mem_filter, mem_univ, true_and, and_true]
    by_cases hi : g i = y <;> by_cases hj : g j = y <;> by_cases hk : g k = y <;>
      simp [hi, hj, hk, tripleVote] at bad ⊢
  have hsum : G.dens + B.dens = 1 := by
    simpa [B,G] using (dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset Z))
      fun z => g z = y)
  have hcover := (dens_le_dens cover).trans (threeUnion (B ×ˢ (B ×ˢ (univ : Finset Z)))
    (B ×ˢ (G ×ˢ B)) (G ×ˢ (B ×ˢ B)))
  simp only [productDensity, dens_univ, mul_one] at hcover
  change E.dens ≤ B.dens * (76/81)
  apply hcover.trans
  change B.dens ≤ 4/9 at hp
  have bp : (B.dens : ℚ) ≤ 4/9 := by exact_mod_cast hp
  have bpg : (G.dens : ℚ) + B.dens = 1 := by exact_mod_cast hsum
  have hquad : (B.dens : ℚ) * (3 - 2 * B.dens) ≤ 76/81 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bp) (show (0 : ℚ) ≤ 19/9 - 2 * B.dens by linarith)]
  have nonneg : (0 : ℚ) ≤ B.dens := by positivity
  exact_mod_cast (show (B.dens : ℚ) * B.dens + B.dens * (G.dens * B.dens) +
      G.dens * (B.dens * B.dens) ≤ B.dens * (76/81) by
    rw [show (G.dens : ℚ) = 1 - B.dens by linarith]
    nlinarith [mul_le_mul_of_nonneg_left hquad nonneg])

private theorem three_pow_succ (j : ℕ) : 3 ^ j + (3 ^ j + 3 ^ j) = 3 ^ (j + 1) := by ring

-- Split a family indexed by `Fin (3 ^ (j + 1))` into three families indexed by `Fin (3 ^ j)`.
private def splitThree (X : Type*) (j : ℕ) :
    (Fin (3 ^ (j + 1)) → X) ≃ (Fin (3 ^ j) → X) × (Fin (3 ^ j) → X) × (Fin (3 ^ j) → X) :=
  ((Equiv.arrowCongr (finCongr (three_pow_succ j).symm) (Equiv.refl X)).trans
    (Fin.appendEquiv _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv _ _).symm)

-- The ternary vote tree: the values at the leaves are combined three at a time by voting.
private def voteTree [DecidableEq F] : (j : ℕ) → (Fin (3 ^ j) → F) → F
  | 0, v => v 0
  | j + 1, v =>
    tripleVote (voteTree j (splitThree F j v).1) (voteTree j (splitThree F j v).2.1)
      (voteTree j (splitThree F j v).2.2)

omit [Field F] in
private theorem voteTree_error {X : Type*} [Fintype X] [Nonempty X] [DecidableEq F] (g : X → F)
    (y : F) (hp : (univ.filter fun x => g x ≠ y).dens ≤ 4 / 9) (j : ℕ) :
    (univ.filter fun z : Fin (3 ^ j) → X => voteTree j (g ∘ z) ≠ y).dens ≤
      (4 / 9) * (76 / 81) ^ j := by
  induction j with
  | zero =>
    have hc := Finset.card_equiv
      (s := univ.filter fun z : Fin (3 ^ 0) → X => voteTree 0 (g ∘ z) ≠ y)
      (t := univ.filter fun x => g x ≠ y) (Equiv.funUnique (Fin 1) X)
      (fun z => by simp only [mem_filter, mem_univ, true_and]; rfl)
    have heq : (univ.filter fun z : Fin (3 ^ 0) → X => voteTree 0 (g ∘ z) ≠ y).dens =
        (univ.filter fun x => g x ≠ y).dens := by
      rw [dens_eq_card_div_card, dens_eq_card_div_card, hc,
        Fintype.card_congr (α := Fin (3 ^ 0) → X) (Equiv.funUnique (Fin 1) X)]
    rw [heq, pow_zero, mul_one]; exact hp
  | succ j ih =>
    let G : (Fin (3 ^ j) → X) → F := fun w => voteTree j (g ∘ w)
    have small : (76 / 81 : ℚ≥0) ≤ 1 := by exact_mod_cast (show (76 : ℚ) / 81 ≤ 1 by norm_num)
    have cap : (4 / 9 : ℚ≥0) * (76 / 81) ^ j ≤ 4 / 9 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) small)
    have hc := Finset.card_equiv
      (s := univ.filter fun z : Fin (3 ^ (j + 1)) → X => voteTree (j + 1) (g ∘ z) ≠ y)
      (t := univ.filter fun w => tripleVote (G w.1) (G w.2.1) (G w.2.2) ≠ y) (splitThree X j)
      (fun z => by simp only [mem_filter, mem_univ, true_and]; rfl)
    have heq : (univ.filter fun z : Fin (3 ^ (j + 1)) → X => voteTree (j + 1) (g ∘ z) ≠ y).dens =
        (univ.filter fun w : (Fin (3 ^ j) → X) × (Fin (3 ^ j) → X) × (Fin (3 ^ j) → X) =>
          tripleVote (G w.1) (G w.2.1) (G w.2.2) ≠ y).dens := by
      simp only [dens_eq_card_div_card, hc, Fintype.card_congr (splitThree X j)]
    rw [heq]
    exact (vote_error G y (ih.trans cap)).trans (by
      rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by positivity))

-- The combining rule in the proof is a ternary vote tree with `3 ^ j` leaves: the one-line
-- estimates at the `3 ^ j` directions are combined three at a time by voting.
/-- **Amplified recovery from independent random lines.** Let $F$ be a finite field with
decidable equality and let $j$ be a natural number. There is a combining function from
$3^j$-tuples of field elements to field elements, the same for every $n+1$ distinct nonzero
nodes $t$, oracle $O$ and $n$-by-$n$ target $A$, with the following property. Whenever the
one-line estimate at $A$ (with nodes $t$ and oracle $O$) is wrong for at most $4/9$ of the
uniform directions, the combined value of the $3^j$ one-line estimates at the directions of a
uniform $3^j$-tuple of directions differs from the permanent of $A$ for at most a fraction
$(4/9)(76/81)^j$ of such tuples. The combining function sees the estimator only through its
values at the tuple's directions.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Appendix 8.A, Theorem 8.30 (Lipton), p. 168,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book interpolates the permanent on a random line over a finite field of size greater than
$3n$ with an oracle of error at most $1/(3n)$, giving high-probability recovery. The combining
rule, $3^j$ directions and error bound $(4/9)(76/81)^j$ are proved here; the source does not
give that rate. -/
theorem exists_amplified_estimator [Fintype F] [DecidableEq F] (j : ℕ) :
    ∃ combine : (Fin (3 ^ j) → F) → F,
      ∀ (t : Fin (n + 1) ↪ Fˣ) (O : Matrix (Fin n) (Fin n) F → F) (A : Matrix (Fin n) (Fin n) F),
        (univ.filter fun R => estimate t O A R ≠ A.permanent).dens ≤ 4 / 9 →
          (univ.filter fun z : Fin (3 ^ j) → Matrix (Fin n) (Fin n) F =>
            combine (fun k => estimate t O A (z k)) ≠ A.permanent).dens ≤
              (4 / 9) * (76 / 81) ^ j :=
  ⟨voteTree j, fun t O A h => voteTree_error (estimate t O A) A.permanent h j⟩

end Matrix.PermanentInterpolation
