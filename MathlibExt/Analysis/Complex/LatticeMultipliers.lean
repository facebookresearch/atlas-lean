/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp

/-! # Entire functions with constant lattice multipliers -/

public section

open Complex Function Set Filter
open scoped Topology

namespace PeriodPair

private lemma exists_rate (L : PeriodPair) (a b : ℝ) : ∃ c : ℂ,
    (c * L.ω₁).re = a ∧ (c * L.ω₂).re = b := by
  let h : ℂ →ₗ[ℝ] ℝ := L.basis.constr ℝ ![a, b]
  let c : ℂ := ⟨h 1, -h I⟩
  have e (z : ℂ) : (c*z).re = h z := by
    have hlin : h (z.re • (1:ℂ) + z.im • I) = z.re * h 1 + z.im * h I := by
      rw [map_add, map_smul, map_smul]; rfl
    have hz : z.re • (1:ℂ) + z.im • I = z := by simp [Complex.real_smul]
    rw [hz] at hlin; rw [hlin, mul_re]; dsimp [c]; ring
  refine ⟨c, ?_, ?_⟩
  · rw [e, ← L.basis_zero]; exact L.basis.constr_basis ℝ ![a,b] 0
  · rw [e, ← L.basis_one]; exact L.basis.constr_basis ℝ ![a,b] 1

private lemma remove_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) (L : PeriodPair) (c : ℂ)
    (h₁ : ∀ z, ‖f (z + L.ω₁)‖ = Real.exp (c * L.ω₁).re * ‖f z‖)
    (h₂ : ∀ z, ‖f (z + L.ω₂)‖ = Real.exp (c * L.ω₂).re * ‖f z‖) :
    ∀ z, f z = f 0 * exp (c*z) := by
  let g (z : ℂ) := f z * exp (-(c*z))
  have hg : Differentiable ℂ g := by dsimp only [g]; fun_prop
  have period (w : ℂ) (H : ∀ z, ‖f (z+w)‖ = Real.exp (c*w).re * ‖f z‖) :
      Periodic (fun z => ‖g z‖) w := by
    intro z; simp only [g, norm_mul, norm_exp, H, mul_add, add_re, neg_re, neg_add_rev,
      Real.exp_add, Real.exp_neg]; field_simp
  have hcompact := IsZLattice.isCompact_range_of_periodic L.lattice (fun z => ‖g z‖)
    hg.continuous.norm (fun z w hw => by
      obtain ⟨m,n,rfl⟩ := L.mem_lattice.mp hw
      exact (((period _ h₁).int_mul m).add_period ((period _ h₂).int_mul n)) z)
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  have hb : Bornology.IsBounded (range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro y ⟨z, rfl⟩
    exact hM (show ‖g z‖ ∈ range (fun w => ‖g w‖) from ⟨z, rfl⟩)
  intro z
  have he := hg.apply_eq_apply_of_bounded hb z 0
  simpa [g, exp_neg, mul_assoc, exp_ne_zero] using congrArg (· * exp (c*z)) he

/-- **Two independent modulus multipliers force an entire exponential.** Let $p,q$ be
real-linearly independent complex numbers, $a,b>0$, and $f$ entire. The identities
$|f(z+p)|=a|f(z)|$ and $|f(z+q)|=b|f(z)|$ hold for every $z$ if and only if there is
$c\in\mathbb C$ with $\operatorname{Re}(cp)=\log a$, $\operatorname{Re}(cq)=\log b$ and
$f(z)=f(0)e^{cz}$ for every $z$. This includes the zero function.

Source: proved here. -/
theorem norm_translate_iff_exp (L : PeriodPair) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((∀ z, ‖f (z + L.ω₁)‖ = a * ‖f z‖) ∧ (∀ z, ‖f (z + L.ω₂)‖ = b * ‖f z‖)) ↔
    ∃ c : ℂ, (c * L.ω₁).re = Real.log a ∧ (c * L.ω₂).re = Real.log b ∧
      ∀ z, f z = f 0 * exp (c * z) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨c, hc, hc'⟩ := exists_rate L (Real.log a) (Real.log b)
    exact ⟨c,hc,hc',remove_growth hf L c (by simpa [hc,Real.exp_log ha] using h₁)
      (by simpa [hc',Real.exp_log hb] using h₂)⟩
  · rintro ⟨c,h₁,h₂,H⟩
    have h (w z : ℂ) : ‖f (z+w)‖ = Real.exp (c*w).re * ‖f z‖ := by
      rw [H (z+w), H z, mul_add, exp_add]; simp only [norm_mul, norm_exp]; ring
    exact ⟨fun z => by simpa [h₁, Real.exp_log ha] using h L.ω₁ z,
      fun z => by simpa [h₂, Real.exp_log hb] using h L.ω₂ z⟩

/-- **Compatibility of two complex multipliers tested on accumulating sets.** Let $p,q$ be
real-linearly independent complex numbers, $a,b$ nonzero complex numbers, and $u,v\in\mathbb C$.
There exists an entire $f$ with $f(0)=1$ such that $f(z+p)=af(z)$ at points arbitrarily close
to but distinct from $u$, and $f(z+q)=bf(z)$ at points arbitrarily close to but distinct from
$v$, if and only if $b=\exp((\log a+2\pi i n)q/p)$ for some integer $n$, with the principal
complex logarithm.

Source: proved here. -/
theorem exists_translate_multipliers_iff (L : PeriodPair) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (u v : ℂ) : (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 1 ∧
      (∃ᶠ z in 𝓝[≠] u, f (z + L.ω₁) = a * f z) ∧
      (∃ᶠ z in 𝓝[≠] v, f (z + L.ω₂) = b * f z)) ↔
      ∃ n : ℤ, b = exp ((log a + n * (2 * (Real.pi : ℂ) * I)) * L.ω₂ / L.ω₁) := by
  have hp : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  constructor
  · rintro ⟨f,hf,h0,h₁,h₂⟩
    have extend (w k t : ℂ) (H : ∃ᶠ z in 𝓝[≠] t, f (z+w) = k*f z) : ∀ z, f (z+w) = k*f z := by
      have hl : Differentiable ℂ (fun z => f (z+w)) := hf.comp (differentiable_id.add_const w)
      have hr : Differentiable ℂ (fun z => k*f z) := hf.const_mul k
      exact congrFun ((hl.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
        (hr.differentiableOn.analyticOnNhd isOpen_univ) H)
    have ha' := extend _ _ _ h₁; have hb' := extend _ _ _ h₂
    have hclass := norm_translate_iff_exp L hf (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
    obtain ⟨c, -, -, h⟩ := hclass.mp
      ⟨fun z => by rw [ha', norm_mul], fun z => by rw [hb', norm_mul]⟩
    have h₁' : exp (c*L.ω₁) = a := by simpa [h L.ω₁, h0] using ha' 0
    have h₂' : exp (c*L.ω₂) = b := by simpa [h L.ω₂, h0] using hb' 0
    obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp (h₁'.trans (exp_log ha).symm)
    exact ⟨n, by rw [← hn, ← h₂']; congr 1; field_simp⟩
  · rintro ⟨n,rfl⟩
    let c := (log a + n * (2 * (Real.pi : ℂ) * I)) / L.ω₁
    have h₁ : exp (c*L.ω₁) = a := by
      apply Eq.trans _ (exp_log ha)
      exact exp_eq_exp_iff_exists_int.mpr ⟨n, div_mul_cancel₀ _ hp⟩
    have h₂ : c * L.ω₂ = (log a + n * (2 * (Real.pi : ℂ) * I)) * L.ω₂ / L.ω₁ := by
      unfold c; ring
    refine ⟨fun z => exp (c*z), by fun_prop, by simp, ?_, ?_⟩
    · apply Eventually.frequently; apply Eventually.of_forall; intro z
      dsimp only; rw [mul_add, exp_add, h₁, mul_comm]
    · apply Eventually.frequently; apply Eventually.of_forall; intro z
      dsimp only; rw [mul_add, exp_add, h₂, mul_comm]

end PeriodPair
