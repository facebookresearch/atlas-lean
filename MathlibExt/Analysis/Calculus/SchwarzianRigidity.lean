/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Rigidity of the real Schwarzian derivative -/

public section

open Set

namespace Real

local notation:max "𝒮" f:max => (fun x : ℝ => deriv (deriv (deriv f)) x / deriv f x -
  (3 / 2) * (deriv (deriv f) x / deriv f x) ^ 2)

private structure Lift (J : Set ℝ) (f k : ℝ → ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  pos : ∀ x ∈ J, 0 < u x
  ratio : ∀ x ∈ J, v x = f x * u x
  wr : ∀ x ∈ J, u x * dv x - du x * v x = 1
  u_deriv : ∀ x ∈ J, HasDerivAt u (du x) x ∧ HasDerivAt du (k x * u x) x
  v_deriv : ∀ x ∈ J, HasDerivAt v (dv x) x ∧ HasDerivAt dv (k x * v x) x

-- The normalized pair is (1,f)/√f'. Both coordinates satisfy y'' = −S(f)y/2.
private noncomputable def normalized {J : Set ℝ} (hJ : IsOpen J) {f k : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f J) (hpos : ∀ x ∈ J, 0 < deriv f x)
    (hk : ∀ x ∈ J, k x = -((𝒮 f) x) / 2) : Lift J f k := by
  let s (x : ℝ) := √(deriv f x)
  let u (x : ℝ) := (s x)⁻¹
  let du (x : ℝ) := -deriv (deriv f) x / (2 * (s x) ^ 3)
  let dv (x : ℝ) := deriv f x * u x + f x * du x
  have hf' : ContDiffOn ℝ 2 (deriv f) J := hf.deriv_of_isOpen hJ (by norm_num)
  have hf'' : ContDiffOn ℝ 1 (deriv (deriv f)) J := hf'.deriv_of_isOpen hJ (by norm_num)
  have df x (hx : x ∈ J) := (hf.differentiableOn (by norm_num)).differentiableAt
    (hJ.mem_nhds hx) |>.hasDerivAt
  have df' x (hx : x ∈ J) := (hf'.differentiableOn (by norm_num)).differentiableAt
    (hJ.mem_nhds hx) |>.hasDerivAt
  have df'' x (hx : x ∈ J) := (hf''.differentiableOn (by norm_num)).differentiableAt
    (hJ.mem_nhds hx) |>.hasDerivAt
  have hs x (hx : x ∈ J) : 0 < s x := sqrt_pos.mpr (hpos x hx)
  have hs₂ x (hx : x ∈ J) : s x ^ 2 = deriv f x := sq_sqrt (hpos x hx).le
  have ds x (hx : x ∈ J) : HasDerivAt s (deriv (deriv f) x / (2 * s x)) x :=
    (df' x hx).sqrt (hpos x hx).ne'
  have hu x (hx : x ∈ J) : HasDerivAt u (du x) x := by
    apply ((ds x hx).fun_inv (hs x hx).ne').congr_deriv
    dsimp only [du]; field_simp [(hs x hx).ne']
  have hdu x (hx : x ∈ J) : HasDerivAt du (k x * u x) x := by
    have hden : 2 * s x ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (hs x hx).ne')
    apply ((df'' x hx).neg.fun_div (((ds x hx).fun_pow 3).const_mul 2) hden).congr_deriv
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, hk x hx, u, ← hs₂ x hx]
    field_simp [(hs x hx).ne']; ring
  refine ⟨u, fun t => f t * u t, du, dv, fun x hx => inv_pos.mpr (hs x hx), fun _ _ => rfl,
    ?_, fun x hx => ⟨hu x hx, hdu x hx⟩, ?_⟩
  · intro x hx; dsimp only [dv, u]; rw [← hs₂ x hx]; field_simp [(hs x hx).ne']; ring
  · intro x hx; refine ⟨(df x hx).fun_mul (hu x hx), ?_⟩
    apply (((df' x hx).fun_mul (hu x hx)).add ((df x hx).fun_mul (hdu x hx))).congr_deriv
    dsimp only [u, du]; rw [← hs₂ x hx]; field_simp [(hs x hx).ne']; ring

private lemma coordinates {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    {f k y dy : ℝ → ℝ} (L : Lift J f k)
    (hy : ∀ x ∈ J, HasDerivAt y (dy x) x ∧ HasDerivAt dy (k x * y x) x) :
    ∃ a b : ℝ, ∀ x ∈ J, y x = a * L.u x + b * L.v x ∧ dy x = a * L.du x + b * L.dv x := by
  have cst {g : ℝ → ℝ} (h : ∀ x ∈ J, HasDerivAt g 0 x) : ∃ a, ∀ x ∈ J, g x = a :=
    ho.exists_is_const_of_deriv_eq_zero hc
      (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h x hx).deriv)
  obtain ⟨a, ha⟩ := cst (g := fun t => y t * L.dv t - dy t * L.v t) (fun x hx =>
    (((hy x hx).1.fun_mul (L.v_deriv x hx).2).sub
      ((hy x hx).2.fun_mul (L.v_deriv x hx).1)).congr_deriv (by ring))
  obtain ⟨b, hb⟩ := cst (g := fun t => dy t * L.u t - y t * L.du t) (fun x hx =>
    (((hy x hx).2.fun_mul (L.u_deriv x hx).1).sub
      ((hy x hx).1.fun_mul (L.u_deriv x hx).2)).congr_deriv (by ring))
  refine ⟨a, b, fun x hx => ?_⟩
  rw [← ha x hx, ← hb x hx]; constructor
  · linear_combination -(y x) * L.wr x hx
  · linear_combination -(dy x) * L.wr x hx

/-- **Fractional-linear rigidity for equal Schwarzian derivatives.** Let $J$ be a nonempty
connected open subset of the real line, and let $f,g:J\to\mathbb R$ be $C^3$ with $f',g'>0$.
Suppose $S(f)=S(g)$ throughout $J$, where $S(f)=f'''/f'-\tfrac32(f''/f')^2$.
Then there are real $A,B,C,D$ with $AD-BC=1$ such that $Cf(x)+D>0$ and
$g(x)=(Af(x)+B)/(Cf(x)+D)$ for every $x\in J$.

Source: proved here. -/
theorem exists_mobius_of_schwarzian_eq {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    (hne : J.Nonempty) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f J) (hg : ContDiffOn ℝ 3 g J)
    (hfp : ∀ x ∈ J, 0 < deriv f x) (hgp : ∀ x ∈ J, 0 < deriv g x) (h : EqOn (𝒮 f) (𝒮 g) J) :
    ∃ A B C D : ℝ, A * D - B * C = 1 ∧ ∀ x ∈ J,
      0 < C * f x + D ∧ g x = (A * f x + B) / (C * f x + D) := by
  let k (x : ℝ) := -((𝒮 f) x) / 2
  let F := normalized ho (k := k) hf hfp (fun _ _ => rfl)
  let G := normalized ho (k := k) hg hgp (fun x hx => congrArg (fun t : ℝ => -t / 2) (h hx))
  obtain ⟨D, C, hu⟩ := coordinates ho hc F G.u_deriv
  obtain ⟨B, A, hv⟩ := coordinates ho hc F G.v_deriv
  obtain ⟨t, ht⟩ := hne
  have hwr := G.wr t ht
  rw [(hu t ht).1, (hu t ht).2, (hv t ht).1, (hv t ht).2] at hwr
  refine ⟨A, B, C, D, ?_, fun x hx => ?_⟩
  · linear_combination hwr - (A*D-B*C) * F.wr t ht
  · have hd : (C * f x + D) * F.u x = G.u x := by
      rw [(hu x hx).1, F.ratio x hx]; ring
    have hn : (A * f x + B) * F.u x = G.v x := by
      rw [(hv x hx).1, F.ratio x hx]; ring
    have hp : 0 < C * f x + D := pos_of_mul_pos_left (hd.trans_gt (G.pos x hx)) (F.pos x hx).le
    refine ⟨hp, (eq_div_iff hp.ne').mpr (mul_right_cancel₀ (F.pos x hx).ne' ?_)⟩
    rw [mul_assoc, hd, ← G.ratio x hx, hn]

/-- **Affine rigidity when the reference function is onto.** Suppose $f,g$ are real $C^3$
functions on a connected open subset $J\subseteq\mathbb R$ with $f',g'>0$ and $f(J)=\mathbb R$.
If $f'''/f'-\tfrac32(f''/f')^2=g'''/g'-\tfrac32(g''/g')^2$ on $J$, then there are real
$u>0$ and $v$ with $g(x)=uf(x)+v$ throughout $J$.

Source: proved here. -/
theorem exists_affine_of_schwarzian_eq_of_surjOn {J : Set ℝ} (ho : IsOpen J)
    (hc : IsPreconnected J) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f J) (hg : ContDiffOn ℝ 3 g J)
    (hfp : ∀ x ∈ J, 0 < deriv f x) (hgp : ∀ x ∈ J, 0 < deriv g x) (h : EqOn (𝒮 f) (𝒮 g) J)
    (hs : SurjOn f J univ) : ∃ u v : ℝ, 0 < u ∧ ∀ x ∈ J, g x = u * f x + v := by
  obtain ⟨t, ht, h₀⟩ := hs (mem_univ (0 : ℝ))
  obtain ⟨A, B, C, D, hdet, hrep⟩ := exists_mobius_of_schwarzian_eq ho hc ⟨t, ht⟩ hf hg hfp hgp h
  have hC : C = 0 := by
    by_contra hn
    obtain ⟨x, hx, he⟩ := hs (mem_univ (-D/C))
    have hp := (hrep x hx).1; rw [he] at hp; field_simp [hn] at hp; linarith
  subst C; simp only [zero_mul, zero_add, mul_zero, sub_zero] at hrep hdet
  have hD := (hrep t ht).1
  have hA : 0 < A := pos_of_mul_pos_left (hdet.trans_gt zero_lt_one) hD.le
  refine ⟨A/D, B/D, div_pos hA hD, fun x hx => ?_⟩
  rw [(hrep x hx).2]; ring

end Real
