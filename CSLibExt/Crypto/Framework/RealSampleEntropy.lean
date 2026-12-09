/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Real sample entropy of a function

For a uniform input, the conditional law given the output is uniform on the output fiber. Its
pointwise information content is the base-two logarithm of the fiber cardinality. Averaging it
over the input gives the finite conditional Shannon entropy, using the range as the output
alphabet so the codomain does not have to be finite.

## References

* Iftach Haitner, Thomas Holenstein, Omer Reingold, Salil Vadhan, and Hoeteck Wee,
  *Inaccessible Entropy II: IE Functions and Universal One-Way Hashing*, Theory of Computing
  16(8), 2020, pp. 1–55, doi:10.4086/toc.2020.v016a008, Definition 3.1 and the two fiber
  formulas following it (pp. 11–12). The statements here allow any finite input alphabet
  rather than just bit strings.
-/

public section

namespace Cslib.Crypto.Framework

open scoped BigOperators ENNReal

variable {α β : Type*} [Fintype α]

/-- **Real sample entropy.** For a function $F : \alpha \to \beta$ on a finite input type and
an input $x : \alpha$, the real sample entropy is $\log_2 |F^{-1}(F(x))|$ bits. The fiber contains
$x$, so its size is positive. The codomain need not be finite; for an empty input type there
is no $x$ at which to evaluate the function.

Source: Haitner, Holenstein, Reingold, Vadhan, and Wee, *Inaccessible Entropy II*, Definition 3.1
and the fiber formulas following it (pp. 11–12). -/
noncomputable def realSampleEntropy (F : α → β) (x : α) : ℝ := by
  classical
  exact Real.logb 2 ((Finset.univ.filter fun y ↦ F y = F x).card : ℝ)

/-- **Computing real sample entropy from an enumerated fiber.** If a finite set `s` contains
exactly the inputs that map to `F x`, then the real sample entropy at `x` is `log₂ |s|`. -/
theorem realSampleEntropy_eq_logb_card_of_mem_iff (F : α → β) (x : α) (s : Finset α)
    (hs : ∀ y, y ∈ s ↔ F y = F x) : realSampleEntropy F x = Real.logb 2 (s.card : ℝ) := by
  classical
  have he : Finset.univ.filter (fun y ↦ F y = F x) = s := by
    ext y
    simp [hs]
  simp only [realSampleEntropy, he]

private theorem mean_eq_of_finite_codomain [Nonempty α] [Fintype β] (F : α → β) :
    (∑ x, realSampleEntropy F x) / Fintype.card α =
      InformationTheory.finiteConditionalEntropy ((PMF.uniformFintype α).map fun x ↦ (F x, x)) := by
  classical
  let N : ℝ := Fintype.card α
  have hN : N ≠ 0 := by dsimp [N]; positivity
  let p := (PMF.uniformFintype α).map fun x ↦ (F x, x)
  have hjoint (b : β) (x : α) : (p (b, x)).toReal = if b = F x then N⁻¹ else 0 := by
    have h : p (b, x) = if b = F x then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := by
      simp only [p, PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    rw [h]
    split_ifs <;> simp [N, ENNReal.toReal_inv]
  have hmarg (b : β) : ((p.map Prod.fst) b).toReal =
      ((Finset.univ.filter fun y ↦ F y = b).card : ℝ) * N⁻¹ := by
    rw [show p.map Prod.fst = (PMF.uniformFintype α).map F from PMF.map_comp _ _ _]
    rw [PMF.toReal_map_apply_of_fintype]
    simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_ite,
      mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, N]
  change (∑ x, realSampleEntropy F x) / N = InformationTheory.finiteConditionalEntropy p
  rw [InformationTheory.finiteConditionalEntropy, Finset.sum_comm, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib, Finset.sum_eq_single (F x)]
  · let s := Finset.univ.filter fun y ↦ F y = F x
    have hs : x ∈ s := by simp [s]
    have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x, hs⟩).ne'
    have hratio : N⁻¹ / ((s.card : ℝ) * N⁻¹) = (s.card : ℝ)⁻¹ := by
      field_simp
    rw [hjoint, ite_eq_left rfl, hmarg]
    change realSampleEntropy F x / N = -(N⁻¹ * Real.logb 2 (N⁻¹ / (↑s.card * N⁻¹)))
    rw [realSampleEntropy_eq_logb_card_of_mem_iff F x s (by simp [s]), hratio, Real.logb_inv]
    ring
  · intro b _ hb
    simp [hjoint, hb]
  · simp

/-- **Expected real sample entropy is conditional entropy.** For a uniform draw `X` from a
nonempty finite type and any function `F`, the mean real sample entropy of `X` equals
$H(X \mid F(X))$ in bits. The joint law is the image of the uniform law under `x ↦ (F x, x)`,
with `F x` regarded as a member of the finite range of `F`. Thus there is no finiteness
assumption on the codomain of `F`. Zero-mass atoms contribute zero.

Source: Haitner, Holenstein, Reingold, Vadhan, and Wee, *Inaccessible Entropy II*, Definition 3.1
and the fiber formulas following it (pp. 11–12). -/
theorem mean_realSampleEntropy_eq_conditionalEntropy [Nonempty α] (F : α → β) :
    letI : Fintype (Set.range F) := Fintype.ofFinite _
    (∑ x, realSampleEntropy F x) / Fintype.card α =
      InformationTheory.finiteConditionalEntropy
        ((PMF.uniformFintype α).map fun x ↦ (Set.rangeFactorization F x, x)) := by
  let : Fintype (Set.range F) := Fintype.ofFinite _
  convert mean_eq_of_finite_codomain (Set.rangeFactorization F) using 2
  apply Finset.sum_congr rfl
  intro x _
  classical
  apply realSampleEntropy_eq_logb_card_of_mem_iff F x
  intro y
  simp

end Cslib.Crypto.Framework
