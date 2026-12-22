/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationStructure.HammingExchangeability.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The column-permutation null and its fixed-margin fibers -/

open MeasureTheory Equiv
open scoped ENNReal

@[expose] public section

namespace Domains.Biology.PopulationStructure.HammingExchangeability

/-- A separate row permutation for every feature (or, when indexed by blocks, every block).

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1 and §4](https://arxiv.org/abs/2109.15261v3). -/
abbrev Permutations (N P : ℕ) := Fin P → Equiv.Perm (Fin N)

/-- Permute the rows of each column separately, leaving feature labels fixed.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1](https://arxiv.org/abs/2109.15261v3). -/
def shuffle {N P : ℕ} (X : Array N P) (σ : Permutations N P) : Array N P :=
  fun i j => X (σ j i) j

/-- Number of one entries in a single column.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, conditional column counts](https://arxiv.org/abs/2109.15261v3). -/
def ones {N : ℕ} (x : Fin N → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- The conditional margin vector consists of the counts of one in each column.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, conditional column counts](https://arxiv.org/abs/2109.15261v3). -/
def margins {N P : ℕ} (X : Array N P) : Fin P → ℕ := fun j => ones (fun i => X i j)

/-- The random-coordinate null in deterministic group-invariance form. For a finite
law this is equivalent to invariance under averaging over a uniform tuple of permutations,
by reindexing that group average. No unconditional column independence is required.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1](https://arxiv.org/abs/2109.15261v3). -/
def ESIF {N P : ℕ} (mass : Array N P → ℝ) : Prop :=
  ∀ X σ, mass (shuffle X σ) = mass X

/-- Invariance under all column permutations implies row exchangeability: use the same
permutation at every column.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1 and §2.1](https://arxiv.org/abs/2109.15261v3).

The diagonal subgroup of the columnwise permutation group gives this implication. -/
theorem ESIF.row_exchangeable {N P : ℕ} {m : Array N P → ℝ} (h : ESIF m)
    (X : Array N P) (σ : Equiv.Perm (Fin N)) : m (fun i => X (σ i)) = m X :=
  h X (fun _ => σ)

/-- The empirical permutation law of a statistic is the uniform average of point masses
whose values are obtained by independent uniform row shuffles of all columns.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1 and Algorithm 1](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def permutationLaw {N P : ℕ} (X : Array N P) : Measure ℝ :=
  ((Fintype.card (Permutations N P) : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ σ : Permutations N P, Measure.dirac (statistic (shuffle X σ))

/-- The exact upper-tail permutation p-value, counting ties conservatively.
The randomized and Monte Carlo variants are different quantities.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1 and Algorithm 1](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def permutationPValue {N P : ℕ} (X : Array N P) : ℝ≥0∞ :=
  permutationLaw X (Set.Ici (statistic X))

/-- Permuting one column preserves its number of one entries.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, fixed-margin resampling](https://arxiv.org/abs/2109.15261v3).

The permutation restricts to an equivalence between the corresponding one-entry subsets. -/
theorem margins_shuffle {N P : ℕ} (X : Array N P) (σ : Permutations N P) :
    margins (shuffle X σ) = margins X := by
  funext j
  unfold margins ones shuffle
  let g : {i : Fin N // X (σ j i) j = true} ≃ {i : Fin N // X i j = true} :=
    (σ j).subtypeEquiv fun _ => Iff.rfl
  simpa [Fintype.card_subtype] using Fintype.card_congr g

/-- The normalized average of a point-mass function over uniform column permutations.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def averagedMass {N P : ℕ} (m : Array N P → ℝ) (X : Array N P) : ℝ :=
  (∑ σ : Permutations N P, m (shuffle X σ)) / Fintype.card (Permutations N P)

/-- Averaging a finite array mass over the permutation group is invariant under every
fixed tuple of column permutations. Consequently, any law fixed by this averaging
also satisfies the deterministic form of the null.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1 and §2.1](https://arxiv.org/abs/2109.15261v3).

Composition with a fixed tuple is a bijection of the indexing tuples. -/
theorem esif_averagedMass {N P : ℕ} (m : Array N P → ℝ) : ESIF (averagedMass m) := by
  intro X τ
  let E : Permutations N P ≃ Permutations N P :=
    { toFun := fun σ j => (σ j).trans (τ j)
      invFun := fun σ j => (σ j).trans (τ j).symm
      left_inv := by intro σ; funext j; ext i; simp
      right_inv := by intro σ; funext j; ext i; simp }
  unfold averagedMass
  congr 1
  exact Fintype.sum_equiv E _ _ fun σ => rfl

/-- Point-mass equality with the uniform-permutation law is equivalent to the group
invariance form of ES&IF, even when the features are marginally dependent.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1 and §2.1](https://arxiv.org/abs/2109.15261v3).

This is the fixed-point property of averaging over a finite group. -/
theorem esif_iff_fixed_average {N P : ℕ} (m : Array N P → ℝ) :
    ESIF m ↔ averagedMass m = m := by
  constructor
  · intro h
    funext X
    have : Nonempty (Permutations N P) := ⟨fun _ => Equiv.refl _⟩
    simp [averagedMass, h X, nsmul_eq_mul]
  · intro h
    rw [← h]
    exact esif_averagedMass m

/-- Each outcome of the shared-bit fixture is fixed by every column permutation. With a
fair bit its two columns are perfectly dependent, despite satisfying exchangeability.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Definition 2.1 and comment after the definition](https://arxiv.org/abs/2109.15261v3).

This counterexample to the independence implication is derived here. -/
theorem shared_bit_counterexample (σ : Permutations 2 2) :
    (∀ b : Bool, shuffle (fun _ _ => b) σ = fun _ _ => b) ∧
    (∑ b : Bool, (if b then (1 : ℝ) / 2 else 0)) ≠
      (∑ b : Bool, (if b then (1 : ℝ) / 2 else 0)) ^ 2 := by
  refine ⟨fun _ => rfl, ?_⟩
  norm_num [Fintype.sum_bool]

private theorem same_count_column_perm {N : ℕ} (x y : Fin N → Bool) (h : ones x = ones y) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, x (σ i) = y i := by
  have hc : Fintype.card {i : Fin N // y i = true} = Fintype.card {i : Fin N // x i = true} := by
    simpa [Fintype.card_subtype, ones] using h.symm
  have hn : Fintype.card {i : Fin N // ¬ y i = true} =
      Fintype.card {i : Fin N // ¬ x i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc]
  let e₁ : {i : Fin N // y i = true} ≃ {i : Fin N // x i = true} := Fintype.equivOfCardEq hc
  let e₀ : {i : Fin N // ¬ y i = true} ≃ {i : Fin N // ¬ x i = true} := Fintype.equivOfCardEq hn
  let E := (Equiv.sumCompl (fun i => y i = true)).symm.trans
    ((Equiv.sumCongr e₁ e₀).trans (Equiv.sumCompl (fun i => x i = true)))
  refine ⟨E, fun i => ?_⟩
  change x (Equiv.sumCompl (fun i => x i = true)
    (Sum.map e₁ e₀ ((Equiv.sumCompl (fun i => y i = true)).symm i))) = y i
  by_cases hi : y i = true
  · have hE : (Equiv.sumCompl (fun i => y i = true)).symm i = Sum.inl ⟨i, hi⟩ :=
      Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin N => y i = true) hi
    rw [hE]
    exact (e₁ ⟨i, hi⟩).2.trans hi.symm
  · have hE : (Equiv.sumCompl (fun i => y i = true)).symm i = Sum.inr ⟨i, hi⟩ :=
      Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin N => y i = true) hi
    rw [hE]
    change x (e₀ ⟨i, hi⟩).val = y i
    have hx := (e₀ ⟨i, hi⟩).2
    cases hy : y i <;> cases hz : x (e₀ ⟨i, hi⟩).val <;> simp_all

/-- The column-permutation orbit is exactly the set of arrays with the given margins.
No separate marginal independence assumption is used for this finite identity.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, fixed-margin fibers](https://arxiv.org/abs/2109.15261v3).

Per column, the permutation is a bijection on the one rows and on their complement. -/
theorem exists_shuffle_iff_margins {N P : ℕ} (X Y : Array N P) :
    (∃ σ : Permutations N P, shuffle X σ = Y) ↔ margins X = margins Y := by
  constructor
  · rintro ⟨σ,rfl⟩
    exact (margins_shuffle X σ).symm
  · intro hm
    have h (j : Fin P) := same_count_column_perm (fun i => X i j) (fun i => Y i j)
      (congrArg (fun a => a j) hm)
    choose σ hs using h
    exact ⟨σ, funext fun i => funext fun j => hs j i⟩

/-- An invariant mass function is constant on each fixed-margin fiber. Thus a fiber
with positive probability has the uniform conditional law.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, conditional null law](https://arxiv.org/abs/2109.15261v3).

Transitivity on the fiber and invariance imply equality of its point masses. -/
theorem ESIF.mass_eq_of_margins_eq {N P : ℕ} {m : Array N P → ℝ} (h : ESIF m)
    {X Y : Array N P} (hm : margins X = margins Y) : m X = m Y := by
  obtain ⟨σ,rfl⟩ := (exists_shuffle_iff_margins X Y).2 hm
  exact (h X σ).symm

private def oneSetEquiv (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun x := Finset.univ.filter fun i => x i = true
  invFun s := fun i => decide (i ∈ s)
  left_inv x := by
    funext i
    cases hi : x i <;> simp [hi]
  right_inv s := by
    ext i
    simp

private theorem card_column_fiber (N c : ℕ) :
    Fintype.card {x : Fin N → Bool // ones x = c} = N.choose c := by
  let S := (Finset.univ : Finset (Fin N)).powersetCard c
  let E : {x : Fin N → Bool // ones x = c} ≃ {s : Finset (Fin N) // s ∈ S} :=
    (oneSetEquiv N).subtypeEquiv fun x => by
      simp [S, Finset.mem_powersetCard, ones, oneSetEquiv]
  rw [Fintype.card_congr E]
  simp [S]

/-- The fixed-margin fiber has exactly the product of the binomial counts for its
columns, including empty fibers for impossible margins and one empty-column array
when `P=0`.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, formula for the size of the fiber](https://arxiv.org/abs/2109.15261v3).

The ordered collection of one-entry subsets identifies the fiber with a finite product. -/
theorem card_margin_fiber (N P : ℕ) (c : Fin P → ℕ) :
    Fintype.card {X : Array N P // margins X = c} = ∏ j, N.choose (c j) := by
  let E : {X : Array N P // margins X = c} ≃
      ((j : Fin P) → {x : Fin N → Bool // ones x = c j}) :=
    { toFun := fun X j => ⟨fun i => X.val i j, congrFun X.property j⟩
      invFun := fun x => ⟨fun i j => (x j).val i, funext fun j => (x j).property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl }
  rw [Fintype.card_congr E, Fintype.card_pi]
  simp only [card_column_fiber]

end Domains.Biology.PopulationStructure.HammingExchangeability
