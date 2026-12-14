/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The coupled configuration prior of multinomial joint fine-mapping

Asimit, Rainbow, Fortune et al. fine-map two diseases jointly with a prior on configurations
`(M₁, M₂)` of causal-variant models that upweights configurations sharing a causal variant by a
factor `κ`, with a normalization `τ(|M₁|, |M₂|)` chosen so that the total prior mass of each
model-size class does not depend on `κ`.

For a region of `n` SNPs (`Fin n`) this module formalizes:

* `card_disjoint`, `card_disjoint_pairs`: of the `C(n, m) C(n, l)` pairs of models of sizes `m`
  and `l`, exactly `C(n, m) C(n − m, l)` are disjoint.
* `coupleWeight κ A B` (`1` for disjoint models, `κ` otherwise) and `sum_coupleWeight`: for a model
  `A` of size `m`, the weights of the size-`l` partners sum to
  `C(n − m, l) + κ (C(n, l) − C(n − m, l))`.
* `tau n m l κ = C(n, l)/(C(n − m, l) + κ (C(n, l) − C(n − m, l)))`, `tau_one` (`τ = 1` at `κ = 1`
  for `l ≤ n`; for `l > n` there are no size-`l` models and Lean's value `τ = 0` is only the
  totalized quotient), and `size_class_mass`: for every `κ > 0`, with priors that depend on a model
  only through its size, the coupled prior gives each size class `(m, l)` the same mass as the
  product prior. The source upweights sharing (`κ ≥ 1`, with `κ = 1` neutral); the algebra also
  covers downweighting, `0 < κ < 1`.
* `total_mass`: the coupled prior's total mass is the product of the two marginal masses. This is
  a real-valued identity with no sign requirement; reading the coupled prior as a probability prior
  additionally needs nonnegative, normalized `π₁` and `π₂`, and then on actual model sizes
  `denom > 0`, `τ > 0` and every coupled entry is nonnegative, with total mass `1`.

The multinomial likelihood, the additive Bayes-factor approximation, the marginal posterior
computation and the calibration of `κ` are not formalized here and are not stated as theorems.

## References

* J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., "Stochastic search and joint fine-mapping
  increases accuracy and identifies previously unreported associations in immune-mediated
  diseases", Nature Communications 10 (2019), Results ("Proposed method for fine-mapping multiple
  diseases") and Supplementary Note 3, Section 3.2, Eqs. (13)–(14).
-/

open Finset

namespace Domains.Biology.StatisticalGenetics.MultinomialFineMapping

/-- The models of size `m` in a region of `n` SNPs.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., "Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in
immune-mediated diseases", Nature Communications 10 (2019), Supplementary Note 3, Section 3.2
(models of a given size). -/
abbrev sized (n m : ℕ) : Finset (Finset (Fin n)) := powersetCard m univ

/-- The size-`l` models disjoint from `A` are the size-`l` subsets of the complement of `A`.

Derived here. -/
theorem disjoint_filter_eq {n : ℕ} (A : Finset (Fin n)) (l : ℕ) :
    (sized n l).filter (fun B => Disjoint A B) = powersetCard l Aᶜ := by
  ext B
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
    subset_compl_iff_disjoint_left]
  exact and_comm

/-- For a model `A` of size `m`, exactly `C(n − m, l)` size-`l` models are disjoint from it.

Derived here.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2 (the count of disjoint pairs). -/
theorem card_disjoint {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m) (l : ℕ) :
    ((sized n l).filter (fun B => Disjoint A B)).card = (n - m).choose l := by
  rw [disjoint_filter_eq, card_powersetCard, card_compl, Fintype.card_fin, hA]

/-- **The disjoint pairs.** Of the pairs of models of sizes `m` and `l`, exactly
`C(n, m) C(n − m, l)` are disjoint.

Derived here.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2 (of the `C(n, m) C(n, l)` pairs, `C(n, m) C(n − m, l)` are
disjoint). -/
theorem card_disjoint_pairs (n m l : ℕ) :
    ∑ A ∈ sized n m, ((sized n l).filter (fun B => Disjoint A B)).card =
      n.choose m * (n - m).choose l := by
  rw [sum_congr rfl fun A hA => card_disjoint (mem_powersetCard.mp hA).2 l, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The coupling weight: `1` for disjoint models and `κ` for models sharing a variant.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2 (the prior display preceding Eq. (13), with the factor `κ` on
configurations sharing a causal variant). -/
def coupleWeight {n : ℕ} (κ : ℝ) (A B : Finset (Fin n)) : ℝ := if Disjoint A B then 1 else κ

/-- The denominator `C(n − m, l) + κ (C(n, l) − C(n − m, l))` of the normalization.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eq. (14). -/
def denom (n m l : ℕ) (κ : ℝ) : ℝ :=
  ((n - m).choose l : ℝ) + κ * ((n.choose l : ℝ) - ((n - m).choose l : ℝ))

/-- For a model `A` of size `m`, the coupling weights of the size-`l` partners sum to
`C(n − m, l) + κ (C(n, l) − C(n − m, l))`.

Derived here. -/
theorem sum_coupleWeight {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m) (l : ℕ) (κ : ℝ) :
    ∑ B ∈ sized n l, coupleWeight κ A B = denom n m l κ := by
  unfold coupleWeight denom
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, card_disjoint hA l]
  have h := card_filter_add_card_filter_not (s := sized n l) (fun B => Disjoint A B)
  rw [card_disjoint hA l, card_powersetCard, card_univ, Fintype.card_fin] at h
  have h' : (((sized n l).filter (fun B => ¬Disjoint A B)).card : ℝ) =
      (n.choose l : ℝ) - ((n - m).choose l : ℝ) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast at this
    linarith
  rw [h']
  ring

/-- The normalization `τ(m, l) = C(n, l)/(C(n − m, l) + κ (C(n, l) − C(n − m, l)))`.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eq. (14) (the model-size normalization `τ_{ij}`). -/
noncomputable def tau (n m l : ℕ) (κ : ℝ) : ℝ := (n.choose l : ℝ) / denom n m l κ

/-- Without coupling (`κ = 1`) the normalization is `1`, for `l ≤ n` (for `l > n` there are no
size-`l` models).

Derived here. -/
theorem tau_one {n l : ℕ} (hl : l ≤ n) (m : ℕ) : tau n m l 1 = 1 := by
  unfold tau denom
  have : (n.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl).ne'
  rw [one_mul, add_sub_cancel, div_self this]

/-- For `κ > 0`, `τ · (C(n − m, l) + κ (C(n, l) − C(n − m, l))) = C(n, l)`; when the denominator
vanishes so does `C(n, l)`, so the totalized quotient is still exact.

Derived here. -/
theorem tau_mul_denom (n m l : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    tau n m l κ * denom n m l κ = n.choose l := by
  unfold tau
  have hle : ((n - m).choose l : ℝ) ≤ (n.choose l : ℝ) := by
    exact_mod_cast Nat.choose_le_choose l (Nat.sub_le n m)
  have h0 : (0 : ℝ) ≤ ((n - m).choose l : ℝ) := Nat.cast_nonneg _
  rcases eq_or_ne (denom n m l κ) 0 with h | h
  · have hC : (n.choose l : ℝ) = 0 := by
      unfold denom at h
      nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hle)]
    rw [h, hC]; simp
  · field_simp

/-- **Each size class keeps its mass.** For `κ > 0` and priors `f`, `g` that depend on a model only
through its size, the coupled prior `f g τ(m, l) κ^{[M₁ ∩ M₂ ≠ ∅]}` gives the size class `(m, l)`
the same total mass as the product prior `f g`.

Derived here, from `sum_coupleWeight` and `tau_mul_denom`.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eqs. (13)–(14) (`τ` is chosen so that the total prior mass on
configurations with given model sizes does not depend on `κ`). -/
theorem size_class_mass (n m l : ℕ) {κ : ℝ} (hκ : 0 < κ) (f g : ℝ) :
    ∑ A ∈ sized n m, ∑ B ∈ sized n l, f * g * tau n m l κ * coupleWeight κ A B =
      ∑ _A ∈ sized n m, ∑ _B ∈ sized n l, f * g := by
  have inner : ∀ A ∈ sized n m,
      ∑ B ∈ sized n l, f * g * tau n m l κ * coupleWeight κ A B = f * g * n.choose l := by
    intro A hA
    rw [← mul_sum, sum_coupleWeight (mem_powersetCard.mp hA).2 l κ, mul_assoc,
      tau_mul_denom n m l hκ]
  rw [sum_congr rfl inner]
  simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The total mass.** For `κ > 0` and size-only priors `π₁(A) = f(|A|)`, `π₂(B) = g(|B|)`, the
coupled prior over all configurations has total mass `(∑ π₁)(∑ π₂)`. This real-valued identity
needs no sign condition; for nonnegative, normalized `π₁` and `π₂` the coupled prior is a
probability prior (its entries are then nonnegative and its total mass is `1`).

Derived here, by summing `size_class_mass` over the model sizes.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eqs. (13)–(14) (the coupled prior has total mass `1` whenever
the marginal priors do). -/
theorem total_mass (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (f g : ℕ → ℝ) :
    ∑ A ∈ (univ : Finset (Fin n)).powerset, ∑ B ∈ (univ : Finset (Fin n)).powerset,
        f A.card * g B.card * tau n A.card B.card κ * coupleWeight κ A B =
      (∑ A ∈ (univ : Finset (Fin n)).powerset, f A.card) *
        ∑ B ∈ (univ : Finset (Fin n)).powerset, g B.card := by
  have hdec : ∀ F : Finset (Fin n) → ℝ, ∑ A ∈ (univ : Finset (Fin n)).powerset, F A =
      ∑ m ∈ range (n + 1), ∑ A ∈ sized n m, F A := by
    intro F
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))]
    · exact sum_congr rfl fun m _ => by rw [sized, powersetCard_eq_filter]
    · intro A _
      have := card_le_univ A
      rw [Fintype.card_fin] at this
      exact mem_range.mpr (by omega)
  rw [sum_mul_sum, hdec]
  rw [hdec (fun A => ∑ B ∈ (univ : Finset (Fin n)).powerset, f A.card * g B.card)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_congr rfl fun A _ => hdec _, sum_congr rfl fun A _ => hdec _, sum_comm,
    sum_comm (s := sized n m)]
  refine sum_congr rfl fun l _ => ?_
  have e1 : ∑ A ∈ sized n m, ∑ B ∈ sized n l,
      f A.card * g B.card * tau n A.card B.card κ * coupleWeight κ A B =
      ∑ A ∈ sized n m, ∑ B ∈ sized n l, f m * g l * tau n m l κ * coupleWeight κ A B :=
    sum_congr rfl fun _ hA => sum_congr rfl fun _ hB => by
      rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
  have e2 : ∑ A ∈ sized n m, ∑ B ∈ sized n l, f A.card * g B.card =
      ∑ A ∈ sized n m, ∑ B ∈ sized n l, f m * g l :=
    sum_congr rfl fun _ hA => sum_congr rfl fun _ hB => by
      rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
  rw [e1, e2, size_class_mass n m l hκ]

end Domains.Biology.StatisticalGenetics.MultinomialFineMapping
