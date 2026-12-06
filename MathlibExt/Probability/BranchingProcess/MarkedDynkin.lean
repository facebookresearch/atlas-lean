/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MarkedIntensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weak first-moment balances from a configuration martingale problem

Work on the probability space of the process itself. The input is a **true martingale** for a
configuration observable compensated by its full generator (two actual jump destinations),
not an evolution equation for an intensity. Its equal expectations and Fubini yield the weak
balance. `generator_sumAtoms` then projects it onto a single generation or onto all marks.
`integral_intensity` identifies the generation pairings with integrals of bounded signed tests.
The mark motion can be time-inhomogeneous, for example `gradientMotion τ (Ψ s)` on smooth tests.

This is a projection theorem, not an existence theorem. One must supply the nonexplosive
configuration process on the whole horizon and verify its martingale domain. Finite configurations
alone imply neither nonexplosion nor a finite expected size. With `b+d ≤ B`, the total jump rate
is at most `B` times the size; `integrable_generator` uses the space-time first moment of that
size and bounded tests and spatial drifts. A local martingale alone is insufficient, and stopping
at an explosion would not verify the formula for the original law. No exchange of an infinite sum
with a derivative, and no smooth density of the intensity, is used. The martingale is stopped at
`T`; before zero the process and filtration can be extended constantly.

Reference: Ventre et al., doi:10.1007/s00285-026-02375-5, §3.1, Proposition 5 (weak system).
-/

@[expose] public section

open MeasureTheory Set Multiset
open scoped NNReal

namespace MathlibExt.Probability.MarkedBranching

variable {E Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The compensated observable: `F (X t ω) - ∫_{(0, t]} generator (A s) (b s) (d s) F (X s ω) ds`,
compensating by the configuration generator along the path. -/
noncomputable def compensated (X : ℝ → Ω → Config E) (A : ℝ → (E → ℝ) → E → ℝ)
    (b d : ℝ → E → ℝ≥0) (F : Config E → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  F (X t ω) - ∫ s in Ioc 0 t, generator (A s) (b s) (d s) F (X s ω)

/-- The martingale domain of a test `F` on `[0, T]`: the compensated observable stopped at `T` is
a martingale for `ℱ` under `P`, and `(ω, s) ↦ generator (A s) (b s) (d s) F (X s ω)` is integrable
for `P ⊗ ds` on `(0, T]`. -/
structure DynkinTest (P : Measure Ω) (ℱ : Filtration ℝ mΩ) (X : ℝ → Ω → Config E)
    (A : ℝ → (E → ℝ) → E → ℝ) (b d : ℝ → E → ℝ≥0) (T : ℝ) (F : Config E → ℝ) : Prop where
  martingale : Martingale (fun t => compensated X A b d F (min t T)) ℱ P
  integrable : Integrable (fun z : Ω × ℝ => generator (A z.2) (b z.2) (d z.2) F (X z.2 z.1))
    (P.prod (volume.restrict (Ioc 0 T)))

/-- If `b x + d x ≤ B` for every mark `x`, then `∑_{p ∈ η} (b + d)(p.2) ≤ |η| B` for every
configuration `η`, counting multiplicity. -/
theorem totalRate_le (b d : E → ℝ≥0) {B : ℝ} (h : ∀ x, (b x : ℝ) + d x ≤ B) (η : Config E) :
    sumAtoms (fun p => (b p.2 : ℝ) + d p.2) η ≤ (η.card : ℝ) * B := by
  apply (le_abs_self _).trans (abs_sumAtoms_le _ η)
  intro p
  rw [abs_of_nonneg (by positivity : 0 ≤ (b p.2 : ℝ) + d p.2)]
  exact h p.2

variable {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {X : ℝ → Ω → Config E}
  {A : ℝ → (E → ℝ) → E → ℝ} {b d : ℝ → E → ℝ≥0} {T : ℝ}

/-- If `b s x + d s x ≤ B` for all `s, x`, `|f p| ≤ K` for every `p`,
`|A s (y ↦ f (k, y)) x| ≤ L` for all `s, k, x`, the population size `(ω, s) ↦ |X s ω|` is
integrable for `P ⊗ ds` on `(0, T]`, and `(ω, s) ↦ generator (A s) (b s) (d s) (sumAtoms f) (X s ω)`
is a.e.-strongly measurable for it, then that function is integrable for `P ⊗ ds` on `(0, T]`;
the single-particle drift is bounded by `L + 2 B K + B K`. -/
theorem integrable_generator {f : ℕ × E → ℝ} {B K L : ℝ}
    (hB : ∀ s x, (b s x : ℝ) + d s x ≤ B) (hf : ∀ p, |f p| ≤ K)
    (hA : ∀ s k x, |A s (fun y => f (k, y)) x| ≤ L)
    (hN : Integrable (fun z : Ω × ℝ => ((X z.2 z.1).card : ℝ)) (P.prod (volume.restrict (Ioc 0 T))))
    (hm : AEStronglyMeasurable (fun z : Ω × ℝ => generator (A z.2) (b z.2) (d z.2) (sumAtoms f)
      (X z.2 z.1)) (P.prod (volume.restrict (Ioc 0 T)))) :
    Integrable (fun z : Ω × ℝ => generator (A z.2) (b z.2) (d z.2) (sumAtoms f) (X z.2 z.1))
      (P.prod (volume.restrict (Ioc 0 T))) := by
  have bound (s : ℝ) (p : ℕ × E) : |drift (A s) (b s) (d s) f p| ≤ L + 2*B*K + B*K := by
    have hb₀ : 0 ≤ (b s p.2 : ℝ) := (b s p.2).coe_nonneg
    have hd₀ : 0 ≤ (d s p.2 : ℝ) := (d s p.2).coe_nonneg
    have h := hB s p.2
    have hB₀ : 0 ≤ B := by linarith
    unfold drift
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (hA s p.1 p.2) ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (b s p.2 : ℝ))]
      exact mul_le_mul (by linarith) (hf _) (abs_nonneg _) (by positivity)
    · rw [abs_neg, abs_mul, abs_of_nonneg (add_nonneg hb₀ hd₀)]
      exact mul_le_mul h (hf _) (abs_nonneg _) hB₀
  apply (hN.const_mul (L + 2*B*K + B*K)).mono' hm
  exact ae_of_all _ fun z => by
    simpa only [Real.norm_eq_abs, generator_sumAtoms, mul_comm (L + 2*B*K + B*K)] using
      abs_sumAtoms_le (bound z.2) (X z.2 z.1)

variable [IsProbabilityMeasure P]

/-- **Dynkin's integrated identity on configuration space.** For a test `F` in the martingale
domain (`DynkinTest` on `[0, T]`), with `0 ≤ T` and `P` a probability measure,
`∫ F (X T ω) dP = ∫ F (X 0 ω) dP + ∫_{(0, T]} ∫ generator (A s) (b s) (d s) F (X s ω) dP ds`. -/
theorem DynkinTest.balance {F : Config E → ℝ} (h : DynkinTest P ℱ X A b d T F) (hT : 0 ≤ T) :
    (∫ ω, F (X T ω) ∂P) = (∫ ω, F (X 0 ω) ∂P) +
      ∫ s in Ioc 0 T, ∫ ω, generator (A s) (b s) (d s) F (X s ω) ∂P := by
  let H (z : Ω × ℝ) := generator (A z.2) (b z.2) (d z.2) F (X z.2 z.1)
  let ν := volume.restrict (Ioc 0 T)
  have hH : Integrable H (P.prod ν) := h.integrable
  have hi : Integrable (fun ω => ∫ s, H (ω,s) ∂ν) P := hH.integral_prod_left
  have ht : Integrable (fun ω => F (X T ω)) P := by
    refine ((h.martingale.integrable T).add hi).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, min_self, compensated, H, ν, sub_add_cancel]
  have h0 : compensated X A b d F 0 = fun ω => F (X 0 ω) := by funext ω; simp [compensated]
  have he' : (∫ ω, compensated X A b d F T ω ∂P) = ∫ ω, F (X 0 ω) ∂P := by
    have he := integral_congr_ae (h.martingale.condExp_ae_eq hT)
    rw [integral_condExp (ℱ.le 0)] at he
    simpa only [min_self, min_eq_left hT, h0] using he
  change (∫ ω, F (X T ω) - (∫ s, H (ω,s) ∂ν) ∂P) = _ at he'
  have swap : (∫ ω, ∫ s, H (ω,s) ∂ν ∂P) = ∫ s, ∫ ω, H (ω,s) ∂P ∂ν :=
    (integral_prod H hH).symm.trans (integral_prod_symm H hH)
  rw [integral_sub ht hi, swap] at he'
  exact sub_eq_iff_eq_add.mp he'

/-- **Weak first-moment equation.** For an additive test `f` in the martingale domain
(`DynkinTest` on `[0, T]`), with `0 ≤ T` and `P` a probability measure,
`moment P (X T) f = moment P (X 0) f + ∫_{(0, T]} moment P (X s) (drift (A s) (b s) (d s) f) ds`.

Source: Ventre et al., J. Math. Biol. 92(5) (2026), Article 68,
doi:10.1007/s00285-026-02375-5, §3.1, Proposition 5. -/
theorem DynkinTest.weak_balance {f : ℕ × E → ℝ} (h : DynkinTest P ℱ X A b d T (sumAtoms f))
    (hT : 0 ≤ T) : moment P (X T) f = moment P (X 0) f +
      ∫ s in Ioc 0 T, moment P (X s) (drift (A s) (b s) (d s) f) := by
  simpa only [moment, generator_sumAtoms] using h.balance hT

/-- **Generation-zero balance.** For `θ` with `atGen 0 θ` in the martingale domain
(`DynkinTest` on `[0, T]`), with `0 ≤ T` and `P` a probability measure,
and `A s` sending constants to `0`,
`moment P (X T) (atGen 0 θ) = moment P (X 0) (atGen 0 θ) +`
`∫_{(0, T]} moment P (X s) (atGen 0 (A s θ - (b s + d s) θ)) ds`.

Source: Ventre et al., J. Math. Biol. 92(5) (2026), Article 68,
doi:10.1007/s00285-026-02375-5, §3.1, Proposition 5. -/
theorem DynkinTest.zero_balance {θ : E → ℝ}
    (h : DynkinTest P ℱ X A b d T (sumAtoms (atGen 0 θ))) (hT : 0 ≤ T)
    (hA : ∀ s, A s (fun _ => 0) = fun _ => 0) :
    moment P (X T) (atGen 0 θ) = moment P (X 0) (atGen 0 θ) + ∫ s in Ioc 0 T,
      moment P (X s) (atGen 0 (fun x => A s θ x - ((b s x : ℝ) + d s x) * θ x)) := by
  have e (s : ℝ) := funext (drift_zero (A s) (hA s) (b s) (d s) θ)
  simpa only [e] using h.weak_balance hT

/-- **Interior-generation balance.** For `θ` with `atGen (m + 1) θ` in the martingale domain
(`DynkinTest` on `[0, T]`), with `0 ≤ T` and `P` a probability measure,
`A s` sending constants to `0`, and both slice integrands integrable for each `s ∈ (0, T]`,
`moment P (X T) (atGen (m + 1) θ) = moment P (X 0) (atGen (m + 1) θ) +`
`∫_{(0, T]} (moment P (X s) (atGen (m + 1) (A s θ - (b s + d s) θ)) +`
`moment P (X s) (atGen m (2 b s θ))) ds`.

Source: Ventre et al., J. Math. Biol. 92(5) (2026), Article 68,
doi:10.1007/s00285-026-02375-5, §3.1, Proposition 5. -/
theorem DynkinTest.succ_balance (m : ℕ) {θ : E → ℝ}
    (h : DynkinTest P ℱ X A b d T (sumAtoms (atGen (m + 1) θ))) (hT : 0 ≤ T)
    (hA : ∀ s, A s (fun _ => 0) = fun _ => 0)
    (hi : ∀ s ∈ Ioc 0 T,
      Integrable (fun ω => sumAtoms
        (atGen (m + 1) (fun x => A s θ x - ((b s x : ℝ) + d s x) * θ x)) (X s ω)) P ∧
      Integrable (fun ω => sumAtoms (atGen m (fun x => 2 * (b s x : ℝ) * θ x)) (X s ω)) P) :
    moment P (X T) (atGen (m + 1) θ) = moment P (X 0) (atGen (m + 1) θ) + ∫ s in Ioc 0 T,
      (moment P (X s) (atGen (m + 1) (fun x => A s θ x - ((b s x : ℝ) + d s x) * θ x)) +
      moment P (X s) (atGen m (fun x => 2 * (b s x : ℝ) * θ x))) := by
  rw [h.weak_balance hT]
  apply congrArg (_ + ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioc : MeasurableSet (Ioc 0 T))] with s hs
  have e := funext (drift_succ (A s) (hA s) (b s) (d s) m θ)
  simp only [moment, e, sumAtoms_add, integral_add (hi s hs).1 (hi s hs).2]

/-- **Generation-blind balance.** For the test `p ↦ θ p.2` in the martingale domain
(`DynkinTest` on `[0, T]`), with `0 ≤ T` and `P` a probability measure,
`moment P (X T) θ = moment P (X 0) θ + ∫_{(0, T]} moment P (X s) (A s θ + (b s - d s) θ) ds`,
with no summability assumption over generations.

Source: Ventre et al., J. Math. Biol. 92(5) (2026), Article 68,
doi:10.1007/s00285-026-02375-5, §3.1, Proposition 5. -/
theorem DynkinTest.total_balance {θ : E → ℝ}
    (h : DynkinTest P ℱ X A b d T (sumAtoms (fun p => θ p.2))) (hT : 0 ≤ T) :
    moment P (X T) (fun p => θ p.2) = moment P (X 0) (fun p => θ p.2) + ∫ s in Ioc 0 T,
      moment P (X s) (fun p => A s θ p.2 + ((b s p.2 : ℝ) - d s p.2) * θ p.2) := by
  have e (s : ℝ) := funext (drift_total (A s) (b s) (d s) θ)
  simpa only [e] using h.weak_balance hT

end MathlibExt.Probability.MarkedBranching
