/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Additive selection and recombination in the two-locus cline -/

open MeasureTheory Set MathlibExt.Biology.PopulationGenetics.Linkage
open scoped NNReal

@[expose] public section

namespace Domains.Biology.PopulationGenetics.TwoLocusCline

/-- Gamete labels `AB`, `Ab`, `aB`, `ab` in Boolean pair notation.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2](https://arxiv.org/abs/1808.03665v2). -/
abbrev Gamete := Bool × Bool

/-- Frequencies of the four gametes at one point of the habitat.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2](https://arxiv.org/abs/1808.03665v2). -/
abbrev Frequencies := Gamete → ℝ

/-- Flip both alleles, giving the complementary gamete `5−j` in the paper's numbering.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.6)](https://arxiv.org/abs/1808.03665v2). -/
def opposite (j : Gamete) : Gamete := (!j.1, !j.2)

/-- Gametes that share exactly one allele with the resident gamete `j`.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.6)](https://arxiv.org/abs/1808.03665v2). -/
def Neighbor (j k : Gamete) : Prop := k ≠ j ∧ k ≠ opposite j

/-- Positive sign for the two coupling gametes and negative for the repulsion gametes.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (2.4)](https://arxiv.org/abs/1808.03665v2). -/
def eta (j : Gamete) : ℝ := if j.1 = j.2 then 1 else -1

/-- Additive gamete score with the allele scores `±α/2` and `±β/2`.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (2.15)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def score (a b : ℝ) (j : Gamete) : ℝ :=
  ((if j.1 then a else -a) + (if j.2 then b else -b)) / 2

/-- Difference between the invading and resident gamete scores, in that order.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.1)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def contrast (a b : ℝ) (k j : Gamete) : ℝ := score a b k - score a b j

/-- The local reaction field from additive selection and recombination. On the simplex,
additivity makes the marginal fitness minus mean fitness equal the gamete score minus
its frequency-weighted mean. This definition uses that reduced formula off simplex as well.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (2.5), (2.6) and (2.16)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def reaction (a b s r : ℝ) (p : Frequencies) (k : Gamete) : ℝ :=
  s * p k * (score a b k - ∑ j, score a b j * p j) - eta k * r * linkageDiseq p

/-- The reduced selection term agrees on the simplex with the diploid fitness definition
`wₖⱼ=sₖ+sⱼ`, `wₖ=∑ⱼ wₖⱼpⱼ`, and `w̄=∑ₖ wₖpₖ`.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (2.2), (2.5) and (2.15)](https://arxiv.org/abs/1808.03665v2).

The average-score reduction is derived here using normalization of the frequencies. -/
theorem reaction_of_diploid_fitness (a b s r : ℝ) (p : Frequencies) (hp : ∑ g, p g = 1)
    (k : Gamete) :
    let marginal := fun i => ∑ j, (score a b i + score a b j) * p j
    reaction a b s r p k =
      s * p k * (marginal k - ∑ j, marginal j * p j) - eta k * r * linkageDiseq p := by
  let w := ∑ j, score a b j * p j
  have hm (i : Gamete) : (∑ j, (score a b i + score a b j) * p j) = score a b i + w := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one]
    rfl
  dsimp only
  simp_rw [hm, add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hp, mul_one]
  unfold reaction w
  ring

/-- A monomorphic state with all mass on the indicated resident gamete.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §4.1](https://arxiv.org/abs/1808.03665v2). -/
def vertex (j : Gamete) : Frequencies := fun k => if k = j then 1 else 0

/-- All four monomorphic states have zero reaction; their spatially constant extensions
also have no diffusion or boundary flux.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §4.1](https://arxiv.org/abs/1808.03665v2).

The local identity is checked by evaluating the four gamete terms. -/
theorem reaction_vertex (a b s r : ℝ) (j k : Gamete) : reaction a b s r (vertex j) k = 0 := by
  obtain ⟨i,j⟩ := j
  obtain ⟨k,l⟩ := k
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [reaction, vertex, eta, linkageDiseq, sum_four]

/-- The linearized reaction on a nonresident gamete. Recombination removes the complementary
perturbation from its own mode and feeds it into both neighboring modes with the same sign.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (3.2) and (4.10)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def linearReaction (a b s r : ℝ) (j : Gamete) (v : Frequencies) (k : Gamete) : ℝ :=
  s * contrast a b k j * v k + (if k = opposite j then -r else r) * v (opposite j)

private theorem ld_on_line (j : Gamete) (v : Frequencies) (t : ℝ) :
    linkageDiseq (fun k => vertex j k + t * v k) =
      t * (eta j * v (opposite j)) + t ^ 2 * linkageDiseq v := by
  obtain ⟨i,j⟩ := j
  cases i <;> cases j <;> norm_num [linkageDiseq, vertex, eta, opposite] <;> ring

private theorem eta_recomb {j k : Gamete} (hk : k ≠ j) (r : ℝ) :
    -(eta k * r * eta j) = (if k = opposite j then -r else r) := by
  obtain ⟨i,j⟩ := j
  obtain ⟨k,l⟩ := k
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp_all [eta, opposite]

/-- Directional derivative of the local reaction at a monomorphic equilibrium. In the
simplex linearization the resident perturbation is reconstructed as the negative sum of
the other components, so only these three derivatives are used.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equations (3.2) and (4.10)](https://arxiv.org/abs/1808.03665v2).

The derivative is proved by expanding the reaction as a quadratic in the displacement. -/
theorem deriv_reaction_vertex (a b s r : ℝ) (j k : Gamete) (hk : k ≠ j) (v : Frequencies) :
    deriv (fun t => reaction a b s r (fun i => vertex j i + t * v i) k) 0 =
      linearReaction a b s r j v k := by
  let c := -(s * v k * (∑ i, score a b i * v i)) - eta k * r * linkageDiseq v
  have hs : ∑ i, score a b i * vertex j i = score a b j := by
    simp [vertex, mul_ite]
  have he : (fun t => reaction a b s r (fun i => vertex j i + t * v i) k) =
      fun t => (linearReaction a b s r j v k) * t + c * t ^ 2 := by
    funext t
    unfold reaction
    rw [ld_on_line]
    have hkj : vertex j k = 0 := ite_eq_right hk
    dsimp only
    simp only [hkj, zero_add, mul_add, Finset.sum_add_distrib, hs]
    have he' : ∑ i, score a b i * (t * v i) = t * ∑ i, score a b i * v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [he']
    unfold linearReaction contrast c
    rw [← eta_recomb hk]
    ring
  rw [he]
  change deriv ((fun t : ℝ => linearReaction a b s r j v k * t) + (fun t => c * t ^ 2)) 0 = _
  have hl := (hasDerivAt_id (0 : ℝ)).const_mul (linearReaction a b s r j v k)
  have hq := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c
  simpa using (hl.add hq).deriv

/-- Real Euclidean habitat coordinates.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2](https://arxiv.org/abs/1808.03665v2). -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A bounded connected open habitat with `C²` boundary, represented by a defining function
negative on its interior and with nonvanishing derivative on the boundary. The derivative
points outward, and its normalization will not matter for the zero-flux condition.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2 and (2.3)](https://arxiv.org/abs/1808.03665v2). -/
structure Habitat (n : ℕ) where
  /-- An ambient defining function, negative in the habitat. -/
  defining : Space n → ℝ
  /-- The regularity order in the source is two, not infinity. -/
  smooth : ContDiff ℝ 2 defining
  /-- The region is nonempty and connected. -/
  connected : IsConnected {x | defining x < 0}
  /-- The region is bounded. -/
  bounded : Bornology.IsBounded {x | defining x < 0}
  /-- No zero gradient at the boundary. -/
  regular : ∀ x, defining x = 0 → fderiv ℝ defining x ≠ 0

/-- The open part of the habitat.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, §2](https://arxiv.org/abs/1808.03665v2). -/
def Habitat.region {n : ℕ} (H : Habitat n) : Set (Space n) := {x | H.defining x < 0}

/-- The normalized integral over the habitat used by the selection criterion.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (3.3)](https://arxiv.org/abs/1808.03665v2). -/
noncomputable def average {n : ℕ} (H : Habitat n) (f : Space n → ℝ) : ℝ :=
  (∫ x in H.region, f x) / volume.real H.region

/-- A function takes both strictly positive and strictly negative values in the interior.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, assumption (A)](https://arxiv.org/abs/1808.03665v2). -/
def SignChanging {n : ℕ} (H : Habitat n) (f : Space n → ℝ) : Prop :=
  (∃ x ∈ H.region, 0 < f x) ∧ (∃ x ∈ H.region, f x < 0)

/-- Both local selection coefficients change sign and admit a common Hölder exponent
strictly between zero and one on the closed habitat.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, assumption (A)](https://arxiv.org/abs/1808.03665v2). -/
def SelectionHypotheses {n : ℕ} (H : Habitat n) (a b : Space n → ℝ) : Prop :=
  SignChanging H a ∧ SignChanging H b ∧ ∃ γ : ℝ≥0, 0 < γ ∧ γ < 1 ∧
    ∃ A B : ℝ≥0,
      HolderOnWith A γ a (closure H.region) ∧ HolderOnWith B γ b (closure H.region)

end Domains.Biology.PopulationGenetics.TwoLocusCline
