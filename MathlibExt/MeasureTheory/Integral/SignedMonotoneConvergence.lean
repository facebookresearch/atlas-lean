/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Monotone convergence for signed extended-real integrals

For a monotone sequence with a first term of finite integral norm, only one sign of the limiting
integral can be infinite. Work with a relation for integral values, so that no value is assigned
when both nonnegative parts have infinite integral.

Source: the signed theorem for an arbitrary measure is proved here. For both monotone directions
with a one-sided integrable bound and Euclidean Lebesgue measure, see A. Freire, *Convergence
Theorems and Fubini’s Theorem*, Math 448 (Spring 2017), p. 1.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Value of a signed extended-real Lebesgue integral.** Given a measure $\mu$ on $X$, a
function $f:X\to[-\infty,\infty]$ has integral $L\in[-\infty,\infty]$ if it is measurable,
at least one of the two nonnegative integrals $P=\int\max(f,0)\,d\mu$ and
$N=\int\max(-f,0)\,d\mu$ is finite, and $L=P-N$.

Source: defined here using the positive- and negative-part convention of Richard F. Bass, *Real
Analysis for Graduate Students*, v5.0, §6.1, Definition 6.1, (6.3), p. 53.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
def HasExtendedLebesgueIntegral (f : X → EReal) (L : EReal) (μ : Measure X) : Prop :=
  Measurable f ∧
    ((∫⁻ x, (f x).toENNReal ∂μ) ≠ ∞ ∨ (∫⁻ x, (-f x).toENNReal ∂μ) ≠ ∞) ∧
    L = (∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) - (∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞).toEReal

/-- **Uniqueness of a signed integral value.** For a measure $\mu$ and an extended-real function
$f$ on its space, if both $L$ and $M$ are integral values of $f$ (measurability and finiteness
of at least one part are required), then $L=M$.

Source: proved here from the defining difference of the two part integrals.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem HasExtendedLebesgueIntegral.unique {f : X → EReal} {L M : EReal}
    (hL : HasExtendedLebesgueIntegral f L μ) (hM : HasExtendedLebesgueIntegral f M μ) : L = M :=
  hL.2.2.trans hM.2.2.symm

/-- **Agreement with nonnegative integration.** For a measurable $g:X\to[0,\infty]$ on a
measure space, its signed extended-real integral value, on viewing $g$ as extended-real, is
its nonnegative integral $\int g\,d\mu$. No finiteness hypothesis is required.

Source: proved here.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem hasExtendedLebesgueIntegral_nonneg (μ : Measure X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    HasExtendedLebesgueIntegral (fun x ↦ (g x : EReal)) (∫⁻ x, g x ∂μ) μ := by
  have hn (x : X) : (-(g x : EReal)).toENNReal = 0 :=
    EReal.toENNReal_of_nonpos (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _))
  have hzero : (∫⁻ x, (-(g x : EReal)).toENNReal ∂μ) = 0 := by simp_rw [hn]; simp
  refine ⟨continuous_coe_ennreal_ereal.measurable.comp hg, Or.inr (hzero ▸ ENNReal.zero_ne_top), ?_⟩
  simp only [EReal.toENNReal_coe, hzero, ENNReal.toEReal_zero, sub_zero]

/-- **Agreement with the real integral.** If $g:X\to\mathbb R$ is measurable and integrable
for $\mu$, then, viewed as an extended-real function, it has signed integral value equal to
its usual real integral embedded in the extended real line.

Source: derived here from the positive- and negative-part formula for the real integral.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem hasExtendedLebesgueIntegral_of_integrable {g : X → ℝ} (hm : Measurable g)
    (hg : Integrable g μ) :
    HasExtendedLebesgueIntegral (fun x ↦ (g x : EReal)) ((∫ x, g x ∂μ) : ℝ) μ := by
  have fin {h : X → ℝ} (hi : Integrable h μ) : (∫⁻ x, ENNReal.ofReal (h x) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (hasFiniteIntegral_iff_eNorm.mp hi.hasFiniteIntegral).ne
      (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (h x))
  refine ⟨measurable_coe_real_ereal.comp hm, Or.inl (fin hg), ?_⟩
  have hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) ≠ ∞ := fin hg.neg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, EReal.coe_sub,
    EReal.coe_ennreal_toReal (fin hg), EReal.coe_ennreal_toReal hneg]
  simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg]

private noncomputable abbrev mass (μ : Measure X) (f : X → EReal) := ∫⁻ x, (f x).toENNReal ∂μ
private noncomputable abbrev value (μ : Measure X) (f : X → EReal) : EReal :=
  (mass μ f : EReal) - (mass μ (-f) : EReal)

private lemma part_le_abs (v : EReal) : v.toENNReal ≤ v.abs := by
  induction v with
  | bot => simp
  | top => simp
  | coe v => simpa only [EReal.real_coe_toENNReal, EReal.abs_def] using
      ENNReal.ofReal_le_ofReal (le_abs_self v)

private lemma mass_mono {f g : X → EReal} (h : f ≤ g) : mass μ f ≤ mass μ g :=
  lintegral_mono fun x ↦ EReal.toENNReal_le_toENNReal (h x)

private lemma tendsto_mass {f : ℕ → X → EReal} {F : X → EReal} (hm : ∀ n, Measurable (f n))
    (ho : Monotone f ∨ Antitone f) (h0 : mass μ (f 0) ≠ ∞)
    (h : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n ↦ mass μ (f n)) atTop (𝓝 (mass μ F)) := by
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (f n x).toENNReal) atTop (𝓝 (F x).toENNReal) :=
    Eventually.of_forall fun x ↦ EReal.continuous_toENNReal.continuousAt.tendsto.comp (h x)
  rcases ho with inc | dec
  · apply lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hm n).ereal_toENNReal.aemeasurable) _ ht
    exact Eventually.of_forall fun x i j hij ↦ EReal.toENNReal_le_toENNReal (inc hij x)
  · apply lintegral_tendsto_of_tendsto_of_antitone
      (fun n ↦ (hm n).ereal_toENNReal.aemeasurable) _ h0 ht
    exact Eventually.of_forall fun x i j hij ↦ EReal.toENNReal_le_toENNReal (dec hij x)

/-- **Monotone convergence for signed integrals with an integrable initial term.** On a measure
space $(X,\mathcal S,\mu)$ let $f_n:X\to[-\infty,\infty]$ be measurable. Suppose the sequence
is pointwise nondecreasing everywhere or pointwise nonincreasing everywhere, and
$\int |f_0|\,d\mu<\infty$. There are a pointwise limit $F$, signed integral values $v_n$ of
$f_n$, and a signed integral value $L$ of $F$, such that $v_n\to L$ in the extended real line.
An integral value requires at least one of the positive- and negative-part integrals to be finite.

Source: proved here in both directions under the initial absolute-integral hypothesis. Compare
D. H. Fremlin, *Measure Theory*, vol. 1,
[§135G(a)](https://www1.essex.ac.uk/maths/people/fremlin/chap13.pdf), for increasing functions
whose extended integrals exist and have supremum greater than $-\infty$.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem exists_tendsto_signed_integrals {f : ℕ → X → EReal} (hm : ∀ n, Measurable (f n))
    (ho : Monotone f ∨ Antitone f) (h0 : (∫⁻ x, (f 0 x).abs ∂μ) ≠ ∞) :
    ∃ (F : X → EReal) (v : ℕ → EReal) (L : EReal),
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) ∧
      (∀ n, HasExtendedLebesgueIntegral (f n) (v n) μ) ∧
      HasExtendedLebesgueIntegral F L μ ∧ Tendsto v atTop (𝓝 L) := by
  obtain ⟨F, hF, ht⟩ : ∃ F : X → EReal, Measurable F ∧
      ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)) := by
    rcases ho with inc | dec
    · exact ⟨fun x ↦ ⨆ n, f n x, Measurable.iSup hm,
        fun x ↦ tendsto_atTop_iSup fun i j hij ↦ inc hij x⟩
    · exact ⟨fun x ↦ ⨅ n, f n x, Measurable.iInf hm,
        fun x ↦ tendsto_atTop_iInf fun i j hij ↦ dec hij x⟩
  have hp0 : mass μ (f 0) ≠ ∞ := ne_top_of_le_ne_top h0 (lintegral_mono fun x ↦ part_le_abs _)
  have hn0 : mass μ (-f 0) ≠ ∞ := ne_top_of_le_ne_top h0 (lintegral_mono fun x ↦ by
    simpa using part_le_abs (-f 0 x))
  have hv : (∀ n, mass μ (f n) ≠ ∞ ∨ mass μ (-f n) ≠ ∞) ∧ (mass μ F ≠ ∞ ∨ mass μ (-F) ≠ ∞) := by
    rcases ho with inc | dec
    · have hle (n) : f 0 ≤ f n := inc (Nat.zero_le n)
      have hFle : f 0 ≤ F := fun x ↦ ge_of_tendsto' (ht x) fun n ↦ hle n x
      exact ⟨fun n ↦ Or.inr (ne_top_of_le_ne_top hn0
        (mass_mono (fun x ↦ EReal.neg_le_neg_iff.mpr (hle n x)))),
        Or.inr (ne_top_of_le_ne_top hn0 (mass_mono fun x ↦ EReal.neg_le_neg_iff.mpr (hFle x)))⟩
    · have hle (n) : f n ≤ f 0 := dec (Nat.zero_le n)
      have hFle : F ≤ f 0 := fun x ↦ le_of_tendsto (ht x) (Eventually.of_forall fun n ↦ hle n x)
      exact ⟨fun n ↦ Or.inl (ne_top_of_le_ne_top hp0 (mass_mono (hle n))),
        Or.inl (ne_top_of_le_ne_top hp0 (mass_mono hFle))⟩
  refine ⟨F, fun n ↦ value μ (f n), value μ F, ht, fun n ↦ ⟨hm n, hv.1 n, rfl⟩,
    ⟨hF, hv.2, rfl⟩, ?_⟩
  have hp := continuous_coe_ennreal_ereal.continuousAt.tendsto.comp (tendsto_mass hm ho hp0 ht)
  have hneg : Monotone (fun n ↦ -f n) ∨ Antitone (fun n ↦ -f n) :=
    ho.elim (fun h ↦ Or.inr fun i j hij x ↦ EReal.neg_le_neg_iff.mpr (h hij x))
      (fun h ↦ Or.inl fun i j hij x ↦ EReal.neg_le_neg_iff.mpr (h hij x))
  have hn := continuous_coe_ennreal_ereal.continuousAt.tendsto.comp
    (tendsto_mass (fun n ↦ (hm n).neg) hneg hn0 (fun x ↦ (ht x).neg))
  apply EReal.continuousAt_add (p := ((mass μ F : EReal), -(mass μ (-F) : EReal))) _ _
    |>.tendsto.comp (hp.prodMk_nhds hn.neg)
  · rcases hv.2 with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  · exact Or.inl (EReal.coe_ennreal_ne_bot _)

end MeasureTheory
