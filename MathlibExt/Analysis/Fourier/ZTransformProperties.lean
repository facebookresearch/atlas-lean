/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ZTransform
public import Mathlib.Data.EReal.Basic

/-!
# The z-transform: region of convergence, shifts and convolution

One statement collecting the region of convergence, the geometric sequences, the shift and
convolution rules and the one-sided transform of `MathlibExt.Analysis.Fourier.ZTransform`.

## References

* M. Vetterli, J. Kovačević, and V. K. Goyal, *Foundations of Signal Processing*,
  Cambridge University Press, 2014, free version v1.1,
  <https://fourierandwavelets.org/FSP_v1.1_2014.pdf>, §3.5, Definition 3.12,
  equations (3.128a,b) and (3.137), and Example 3.23.
-/

public section

namespace MathlibExt.Analysis.Fourier.ZTransform

open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution (intConv)

-- The right-sided geometric transform in the form `1 / (1 - α z⁻¹)`.
private theorem geomRight_eq {α z : ℂ} (hz : z ∈ roc (geomRight α)) :
    zTransform (geomRight α) z = 1 / (1 - α * z⁻¹) := by
  rw [zTransform_geomRight hz, show (1 : ℂ) - α * z⁻¹ = (z - α) / z by field_simp [hz.1],
    one_div_div]

-- The ROC is empty, a circle, or an annulus with or without its boundary circles.
private theorem roc_classification (x : ℤ → ℂ) :
    roc x = ∅ ∨ (∃ r : ℝ, 0 < r ∧ roc x = {z | ‖z‖ = r}) ∨
      ∃ ρ₁ ρ₂ : EReal, 0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧
        {z : ℂ | ρ₁ < ‖z‖ ∧ (‖z‖ : EReal) < ρ₂} ⊆ roc x ∧
        roc x ⊆ {z : ℂ | ρ₁ ≤ ‖z‖ ∧ (‖z‖ : EReal) ≤ ρ₂} := by
  have hmem (z : ℂ) : z ∈ roc x ↔ ‖z‖ ∈ rocRadii x := mem_roc_iff_norm_mem_rocRadii
  rcases (rocRadii x).eq_empty_or_nonempty with hS | ⟨p, hp⟩
  · left
    ext z
    simp [hmem, hS]
  by_cases hsub : (rocRadii x).Subsingleton
  · refine Or.inr (Or.inl ⟨p, hp.1, ?_⟩)
    ext z
    simp only [Set.mem_ofPred_eq, hmem]
    exact ⟨fun h ↦ hsub h hp, fun h ↦ h ▸ hp⟩
  refine Or.inr (Or.inr ?_)
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hsub
  set T : Set EReal := (↑) '' rocRadii x
  have hlt {a b : ℝ} (ha : a ∈ rocRadii x) (hb : b ∈ rocRadii x) (h : a < b) :
      sInf T < sSup T :=
    (sInf_le (Set.mem_image_of_mem _ ha)).trans_lt
      ((EReal.coe_lt_coe_iff.mpr h).trans_le (le_sSup (Set.mem_image_of_mem _ hb)))
  refine ⟨sInf T, sSup T, le_sInf ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact_mod_cast hr.1.le
  · rcases lt_or_gt_of_ne huv with h | h
    · exact hlt hu hv h
    · exact hlt hv hu h
  · rintro z ⟨h₁, h₂⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := sInf_lt_iff.mp h₁
    obtain ⟨_, ⟨t, ht, rfl⟩, ht'⟩ := lt_sSup_iff.mp h₂
    exact (hmem z).mpr ((ordConnected_rocRadii x).out hs ht
      ⟨(EReal.coe_lt_coe_iff.mp hs').le, (EReal.coe_lt_coe_iff.mp ht').le⟩)
  · intro z hz
    exact ⟨sInf_le (Set.mem_image_of_mem _ ((hmem z).mp hz)),
      le_sSup (Set.mem_image_of_mem _ ((hmem z).mp hz))⟩

/-- **The z-transform: region of convergence, shifts and convolution.** For
$x : \mathbb Z \to \mathbb C$, the z-transform $X(z) = \sum_{n \in \mathbb Z} x_n z^{-n}$ is taken
on its region of convergence $\mathrm{ROC}_x$, the set of $z \ne 0$ at which
$\sum_n |x_n| |z|^{-n} < \infty$. A point $z$ lies in $\mathrm{ROC}_x$ if and only if $|z|$ lies in
the set of radii $r > 0$ with $\sum_n |x_n| r^{-n} < \infty$; so two points of equal modulus are
both in $\mathrm{ROC}_x$ or both outside it; and that set of radii is order-connected, that is,
an interval of $(0, \infty)$, possibly empty or a single radius. Hence $\mathrm{ROC}_x$ is empty,
or a circle $\{|z| = r\}$ with $r > 0$, or, for some extended reals
$0 \le \rho_1 < \rho_2 \le \infty$, contains the annulus $\{\rho_1 < |z| < \rho_2\}$ and is
contained in $\{\rho_1 \le |z| \le \rho_2\}$, so that it is that annulus with or without either
boundary circle. Moreover:

1. For $\alpha \ne 0$, the right-sided sequence $x_n = \alpha^n$ ($n \ge 0$), $x_n = 0$
   ($n < 0$) has $\mathrm{ROC}_x = \{|z| > |\alpha|\}$ and
   $X(z) = 1/(1 - \alpha z^{-1}) = z/(z - \alpha)$ there; the left-sided sequence
   $y_n = -\alpha^n$ ($n \le -1$), $y_n = 0$ ($n \ge 0$) has
   $\mathrm{ROC}_y = \{0 < |z| < |\alpha|\}$ and $Y(z) = z/(z - \alpha)$ there; the two regions
   are disjoint and the two sequences differ.
2. For $n_0 \in \mathbb Z$, the delayed sequence $(x_{n - n_0})_n$ has region of convergence
   $\mathrm{ROC}_x$, and transform $z^{-n_0} X(z)$ at each $z \in \mathrm{ROC}_x$.
3. If $z \in \mathrm{ROC}_h \cap \mathrm{ROC}_x$, then for every $n$ the series
   $(h * x)_n = \sum_k h_k x_{n-k}$ converges absolutely, $z \in \mathrm{ROC}_{h * x}$, and the
   transform of $h * x$ at $z$ is $H(z) X(z)$.
4. For a one-sided sequence $x : \mathbb N \to \mathbb C$, the one-sided transform $X_+(z)$ is the
   transform of the extension of $x$ by zero to $\mathbb Z$; its region of convergence is the
   set of $z \ne 0$ with $\sum_{n \ge 0} |x_n| |z|^{-n} < \infty$, and there
   $X_+(z) = \sum_{n \ge 0} x_n z^{-n}$, the advanced sequence $x'_n = x_{n+1}$ has $z$ in its
   region of convergence, and $X'_+(z) = z (X_+(z) - x_0)$. The convolution of the zero
   extensions of $h$ and $x$ at $n \ge 0$ is the finite sum $\sum_{k=0}^{n} h_k x_{n-k}$, and the
   one-sided transform of that finite causal convolution is $H_+(z) X_+(z)$ wherever both
   one-sided series converge absolutely.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, free
version v1.1 (2014), §3.5: Definition 3.12 (p. 235), (3.128a)–(3.128b) (pp. 236–237), (3.137)
(p. 241), Example 3.23 and the table of properties (pp. 242–243); the one-sided transform of
part 4 and the classification of the region of convergence with its boundary circles are derived
here. -/
theorem zTransform_roc_geom_shift_conv :
    (∀ (x : ℤ → ℂ) (z : ℂ), z ∈ roc x ↔ ‖z‖ ∈ rocRadii x) ∧
    (∀ (x : ℤ → ℂ) (z w : ℂ), ‖z‖ = ‖w‖ → (z ∈ roc x ↔ w ∈ roc x)) ∧
    (∀ x : ℤ → ℂ, Set.OrdConnected (rocRadii x)) ∧
    (∀ x : ℤ → ℂ, roc x = ∅ ∨ (∃ r : ℝ, 0 < r ∧ roc x = {z | ‖z‖ = r}) ∨
      ∃ ρ₁ ρ₂ : EReal, 0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧
        {z : ℂ | ρ₁ < ‖z‖ ∧ (‖z‖ : EReal) < ρ₂} ⊆ roc x ∧
        roc x ⊆ {z : ℂ | ρ₁ ≤ ‖z‖ ∧ (‖z‖ : EReal) ≤ ρ₂}) ∧
    (∀ α : ℂ, α ≠ 0 →
      (∀ z, z ∈ roc (geomRight α) ↔ ‖α‖ < ‖z‖) ∧
      (∀ z ∈ roc (geomRight α),
        zTransform (geomRight α) z = 1 / (1 - α * z⁻¹) ∧
          zTransform (geomRight α) z = z / (z - α)) ∧
      (∀ z, z ∈ roc (geomLeft α) ↔ 0 < ‖z‖ ∧ ‖z‖ < ‖α‖) ∧
      (∀ z ∈ roc (geomLeft α), zTransform (geomLeft α) z = z / (z - α)) ∧
      Disjoint (roc (geomRight α)) (roc (geomLeft α)) ∧ geomRight α ≠ geomLeft α) ∧
    (∀ (x : ℤ → ℂ) (n₀ : ℤ),
      roc (fun n ↦ x (n - n₀)) = roc x ∧
      ∀ z ∈ roc x, zTransform (fun n ↦ x (n - n₀)) z = z ^ (-n₀) * zTransform x z) ∧
    (∀ (h x : ℤ → ℂ) (z : ℂ), z ∈ roc h → z ∈ roc x →
      (∀ n : ℤ, Summable fun k : ℤ ↦ ‖h k * x (n - k)‖) ∧ z ∈ roc (intConv h x) ∧
      zTransform (intConv h x) z = zTransform h z * zTransform x z) ∧
    (∀ (x : ℕ → ℂ) (z : ℂ),
      z ∈ oneSidedRoc x ↔ z ≠ 0 ∧ Summable fun n : ℕ ↦ ‖x n * z ^ (-(n : ℤ))‖) ∧
    (∀ (x : ℕ → ℂ) (z : ℂ), z ∈ oneSidedRoc x →
      zTransformOneSided x z = ∑' n : ℕ, x n * z ^ (-(n : ℤ)) ∧
      z ∈ oneSidedRoc (fun n ↦ x (n + 1)) ∧
      zTransformOneSided (fun n ↦ x (n + 1)) z = z * (zTransformOneSided x z - x 0)) ∧
    (∀ (h x : ℕ → ℂ) (n : ℕ),
      intConv (ControlTheory.zeroExt ℂ ℂ h) (ControlTheory.zeroExt ℂ ℂ x) (n : ℤ) =
        ∑ k ∈ Finset.range (n + 1), h k * x (n - k)) ∧
    (∀ (h x : ℕ → ℂ) (z : ℂ), z ∈ oneSidedRoc h → z ∈ oneSidedRoc x →
      zTransformOneSided (ControlTheory.causalConv h x) z =
        zTransformOneSided h z * zTransformOneSided x z) := by
  refine ⟨fun _ _ ↦ mem_roc_iff_norm_mem_rocRadii, fun _ _ _ ↦ mem_roc_iff_of_norm_eq,
    ordConnected_rocRadii, roc_classification, fun α hα ↦ ⟨fun _ ↦ mem_roc_geomRight_iff,
      fun _ hz ↦ ⟨geomRight_eq hz, zTransform_geomRight hz⟩, fun _ ↦ mem_roc_geomLeft_iff hα,
      fun _ ↦ zTransform_geomLeft hα, roc_geomRight_disjoint_geomLeft hα, fun he ↦ ?_⟩,
    fun x n₀ ↦ ⟨roc_shift n₀ x, fun _ hz ↦ zTransform_shift hz n₀⟩,
    fun _ _ _ hh hx ↦ ⟨summable_norm_intConv_term hh hx, mem_roc_intConv hh hx,
      zTransform_intConv hh hx⟩,
    fun _ _ ↦ mem_oneSidedRoc_iff,
    fun _ _ hz ↦ ⟨zTransformOneSided_eq_tsum hz, mem_oneSidedRoc_advance hz,
      zTransformOneSided_advance hz⟩,
    fun h x n ↦ by
      rw [intConv_zeroExt_nat]
      simp only [ControlTheory.causalConv, AdditiveCombinatorics.sumConv_apply],
    fun _ _ _ hh hx ↦ zTransformOneSided_causalConv hh hx⟩
  simpa [geomRight, geomLeft] using congrFun he 0

end MathlibExt.Analysis.Fourier.ZTransform
