/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace InformationTheory
open Set

private def mix (p u v : ℝ) := (1-p)*u+p*v

private lemma range_mix {p u v : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : mix p u v ∈ Icc (0 : ℝ) 1 := by
  have a := sub_nonneg.mpr hp.2
  exact ⟨add_nonneg (mul_nonneg a hu.1) (mul_nonneg hp.1 hv.1),by
    dsimp only [mix];nlinarith only [mul_nonneg a (sub_nonneg.mpr hu.2),
      mul_nonneg hp.1 (sub_nonneg.mpr hv.2)]⟩

/-- **The binary Blackwell order has an explicit parallelogram criterion and a unique kernel.**
Under the two hypotheses, let the source bit have success probabilities $p_0<p_1$ and the
target bit have probabilities $q_0,q_1$. Put $d=p_1-p_0$, $a=p_1 q_0-p_0 q_1$ and
$b=(1-p_0)q_1-(1-p_1)q_0$. The target is obtainable by randomizing the source bit exactly
when both $a$ and $b$ lie between zero and $d$, inclusive. This is also equivalent to
inclusion of the two complete randomized testing regions. The kernel is then uniquely
given by success probabilities $a/d$ and $b/d$ on source zero and one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.1(a,b), p. 329, asks for the relationship between
testing-region inclusion and channel degradation. The equivalence, determinant inequalities
and unique kernel are proved here for two binary experiments with distinct source parameters.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_blackwell_parallelogram {p₀ p₁ q₀ q₁ : ℝ} (hlt : p₀ < p₁) :
    let I := Icc (0 : ℝ) 1
    let m := fun p u v : ℝ => (1-p)*u+p*v
    let region := fun a b : ℝ => {z : ℝ × ℝ | ∃ u ∈ I, ∃ v ∈ I, z=(m a u v,m b u v)}
    let d := p₁-p₀
    let a := p₁*q₀-p₀*q₁
    let b := (1-p₀)*q₁-(1-p₁)*q₀
    let K := fun u v : ℝ => u ∈ I ∧ v ∈ I ∧ m p₀ u v=q₀ ∧ m p₁ u v=q₁
    (region q₀ q₁ ⊆ region p₀ p₁ ↔ ∃ u v,K u v) ∧
      ((∃ u v,K u v) ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d) ∧
      ∀ u v, K u v ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d ∧ u = a/d ∧ v = b/d := by
  intro I m region d a b K
  have hd : 0 < d := sub_pos.mpr hlt
  have inv (u v : ℝ) (h : K u v) : a=u*d ∧ b=v*d := by
    obtain ⟨_,_,h₀,h₁⟩ := h
    dsimp only [a,b,d];rw [←h₀,←h₁];dsimp only [m];constructor <;> ring
  have cert (u v : ℝ) : K u v ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d ∧ u=a/d ∧ v=b/d := by
    constructor
    · intro h;obtain ⟨ea,eb⟩ := inv u v h
      have bound (x : ℝ) (hx : x ∈ I) : x*d ∈ Icc 0 d :=
        ⟨mul_nonneg hx.1 hd.le,by simpa using mul_le_mul_of_nonneg_right hx.2 hd.le⟩
      exact ⟨ea ▸ bound u h.1,eb ▸ bound v h.2.1,(eq_div_iff hd.ne').mpr ea.symm,
        (eq_div_iff hd.ne').mpr eb.symm⟩
    · rintro ⟨ha,hb,rfl,rfl⟩
      refine ⟨⟨div_nonneg ha.1 hd.le,(div_le_one hd).mpr ha.2⟩,
        ⟨div_nonneg hb.1 hd.le,(div_le_one hd).mpr hb.2⟩,?_,?_⟩ <;>
        dsimp only [m] <;> field_simp [hd.ne'] <;> dsimp only [a,b,d] <;> ring
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,cert⟩
  · intro incl
    have z : (q₀,q₁) ∈ region q₀ q₁ := ⟨0,⟨le_rfl,zero_le_one⟩,1,⟨zero_le_one,le_rfl⟩,by simp [m]⟩
    obtain ⟨u,hu,v,hv,e⟩ := incl z
    exact ⟨u,v,hu,hv,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  · rintro ⟨u,v,hu,hv,h₀,h₁⟩ z ⟨i,hi,j,hj,rfl⟩
    refine ⟨m u i j,range_mix hu hi hj,m v i j,range_mix hv hi hj,?_⟩
    rw [←h₀,←h₁];dsimp only [m];congr 1 <;> ring
  · rintro ⟨u,v,h⟩;exact ⟨((cert u v).mp h).1,((cert u v).mp h).2.1⟩
  · rintro ⟨ha,hb⟩;exact ⟨a/d,b/d,(cert _ _).mpr ⟨ha,hb,rfl,rfl⟩⟩

end InformationTheory
