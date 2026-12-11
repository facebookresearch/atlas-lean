/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.GreedyMinima
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic

/-!
# Equality in the planar Hermite bound

The earlier planar Hermite constant calculation supplies the normalization and the reduction
argument. Equality forces both inequalities in reduction to be tight. This identifies every
extremizer up to a determinant-one integral change of basis and a positive scaling.
-/

namespace MetaMathlibExt
open Matrix
private def q (A B C x y : ℝ) := A*x^2 + 2*B*x*y + C*y^2

private lemma q_eval {Y : Matrix (Fin 2) (Fin 2) ℝ} (h : Y.IsHermitian) (v : Fin 2 → ℝ) :
    v ⬝ᵥ Y *ᵥ v = q (Y 0 0) (Y 0 1) (Y 1 1) (v 0) (v 1) := by
  have hs : Y 1 0 = Y 0 1 := by simpa using h.apply 0 1
  simp [dotProduct, mulVec, Fin.sum_univ_two, q, hs]; ring

private lemma primitive_min {A B C m : ℝ} (hm : 0 < m) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) (he : q A B C x y = m)
    (hmin : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → m ≤ q A B C i j) : Int.gcd x y = 1 := by
  have h₀ : Int.gcd x y ≠ 0 := fun e ↦ by obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp e; simp at hxy
  by_contra! hn
  have hg : 1 < Int.gcd x y := by omega
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x y
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! H; simp only [H.1, H.2, mul_zero] at hu hv
    exact hxy.elim (· hu) (· hv)
  have hle := hmin u v hne
  have hmul : m = (Int.gcd x y : ℝ)^2 * q A B C u v := by
    calc m = q A B C x y := he.symm
         _ = _ := by
           nth_rw 1 [hu]
           conv_lhs => arg 5; rw [hv]
           unfold q; push_cast; ring
  have hgr : 1 < (Int.gcd x y : ℝ) := by exact_mod_cast hg
  have HH := mul_lt_mul_of_pos_right (show (1 : ℝ) < (Int.gcd x y : ℝ)^2 by nlinarith)
    (lt_of_lt_of_le hm hle)
  linarith

private lemma equalityBasis {A B C m : ℝ} (hm : 0 < m) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) (he : q A B C x y = m)
    (hmin : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → m ≤ q A B C i j) (bound : 3*m^2 = 4*(A*C-B^2)) :
    ∃ u v s t : ℤ, u*t-v*s=1 ∧ ∀ i j : ℝ,
      q A B C (u*i+s*j) (v*i+t*j) = m*(i^2+i*j+j^2) := by
  have hg := primitive_min hm hxy he hmin
  let u := -Int.gcdB x y; let v := Int.gcdA x y
  have hdet : x*v-y*u = 1 := by
    have h := Int.gcd_eq_gcd_ab x y; rw [hg, Nat.cast_one] at h; dsimp [u,v]; linear_combination -h
  let dot (i j : ℝ) := A*x*i+B*(x*j+y*i)+C*y*j
  let t := round (dot u v/m)
  let U := u - t*x; let V := v - t*y
  have hD : x*V-y*U = 1 := by dsimp [U,V]; linear_combination hdet
  have hm' := hmin U V (by by_contra! H; simp [H.1,H.2] at hD)
  have hd : dot U V = dot u v - t*m := by
    dsimp [U,V,dot]; push_cast; unfold q at he; linear_combination -t*he
  have ⟨hl,hh⟩ := abs_le.mp (abs_sub_round (dot u v/m))
  change -(1/2 : ℝ) ≤ dot u v / m - (t : ℝ) at hl
  change dot u v / m - (t : ℝ) ≤ 1/2 at hh
  have hl' := (le_div_iff₀ hm).mp (show (t : ℝ)-1/2 ≤ dot u v/m by linarith)
  have hh' := (div_le_iff₀ hm).mp (show dot u v/m ≤ (t : ℝ)+1/2 by linarith)
  have hsq := mul_nonneg (show 0 ≤ m/2-dot U V by linarith) (show 0 ≤ m/2+dot U V by linarith)
  have detR : (x : ℝ)*V-(y : ℝ)*U = 1 := by exact_mod_cast hD
  have id : m*q A B C U V - (dot U V)^2 = A*C-B^2 := by
    calc m*q A B C U V - (dot U V)^2 = (A*C-B^2)*((x : ℝ)*V-(y : ℝ)*U)^2 := by
          rw [← he]; unfold dot q; ring
         _ = _ := by rw [detR]; ring
  have cEq : q A B C U V=m := by nlinarith [mul_nonneg (sub_nonneg.mpr hm') hm.le]
  have be : dot U V=m/2 ∨ dot U V= -(m/2) := by
    rw [cEq] at id; apply (sq_eq_sq_iff_eq_or_eq_neg.mp _); nlinarith [id,bound]
  have eval (i j : ℝ) : q A B C (x*i+U*j) (y*i+V*j) = m*i^2+2*dot U V*i*j+m*j^2 := by
    calc _ = q A B C x y*i^2+2*dot U V*i*j+q A B C U V*j^2 := by unfold dot q; ring
         _ = _ := by rw [he,cEq]
  rcases be with b|b
  · refine ⟨x,y,U,V,hD,fun i j ↦ ?_⟩; rw [eval,b]; ring
  · refine ⟨x,y,U+x,V+y,by linear_combination hD,fun i j ↦ ?_⟩
    have H := eval (i+j) j; rw [b] at H; push_cast
    convert H using 2 <;> ring

/-- **The hexagonal form is the only planar Hermite extremizer up to scale and integral basis.**
For a positive definite real symmetric $2\times2$ matrix $Y$ with first minimum $m=\min_{v\in\mathbb
Z^2\setminus0}v^{\mathsf T}Yv$, the equality $m/\sqrt{\det Y}=2/\sqrt3$ holds exactly when
$v^{\mathsf T}Yv=c\,(a^2+ab+b^2)$ for some $c>0$, after the substitution $v=(xa+sb,\ ya+tb)$ with
integers $xt-ys=1$.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §9.5,
Theorem 9.13, p. 49, with binary reduction in Lemma 9.12, p. 48,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf>.
The earlier planar Hermite constant calculation proves attainment; this states its equality case. -/
public theorem planar_hermite_equality_iff_hexagonal_form (Y : Matrix (Fin 2) (Fin 2) ℝ)
    (hY : Y.PosDef) : hY.succMin 0 / Real.sqrt Y.det = 2 / Real.sqrt 3 ↔
      ∃ (c : ℝ) (x y s t : ℤ), 0 < c ∧ x*t-y*s=1 ∧ ∀ a b : ℝ,
        let v := ![(x:ℝ)*a+s*b,(y:ℝ)*a+t*b]
        v ⬝ᵥ Y *ᵥ v = c * (a^2+a*b+b^2) := by
  let m := hY.succMin 0; let v := hY.greedyMinVec 0
  have hm : 0 < m := hY.succMin_pos 0
  have he : q (Y 0 0) (Y 0 1) (Y 1 1) (v 0) (v 1) = m :=
    (q_eval hY.isHermitian (Int.cast ∘ v)).symm
  have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by by_contra! H; simp [H.1,H.2,q] at he; linarith
  have hmin (i j : ℤ) (hne : i ≠ 0 ∨ j ≠ 0) : m ≤ q (Y 0 0) (Y 0 1) (Y 1 1) i j := by
    have hz : (![i,j] : Fin 2 → ℤ) ≠ 0 := by
      intro e; exact hne.elim (· (congrFun e 0)) (· (congrFun e 1))
    have hh := hY.isGreedyMinima_greedyMinVec.le_of_ne_zero (by decide : 0 < 2) hz
    rw [q_eval hY.isHermitian (Int.cast ∘ ![i,j])] at hh; exact hh
  have hs : Y 1 0=Y 0 1 := by simpa using hY.isHermitian.apply 0 1
  have det : Y.det=Y 0 0*Y 1 1-(Y 0 1)^2 := by rw [det_fin_two,hs,pow_two]
  have hd := Real.sq_sqrt hY.det_pos.le
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · intro h; rw [div_eq_div_iff (Real.sqrt_pos.mpr hY.det_pos).ne' (by positivity)] at h
    change m * _ = _ at h
    have B := congrArg (· ^ 2) h
    simp only [mul_pow,hd,h3] at B
    obtain ⟨x,y,s,t,D,H⟩ := equalityBasis hm hn he hmin (by nlinarith [det])
    refine ⟨m,x,y,s,t,hm,D,fun a b ↦ ?_⟩; exact (q_eval hY.isHermitian _).trans (H a b)
  · rintro ⟨c,x,y,s,t,hc,D,H⟩
    have E (a b : ℝ) := (q_eval hY.isHermitian _).symm.trans (H a b)
    change ∀ a b : ℝ, q _ _ _ (x*a+s*b) (y*a+t*b)=c*(a^2+a*b+b^2) at E
    have hx : x≠0 ∨ y≠0 := by by_contra! h; simp [h.1,h.2] at D
    have u0 := E 1 0; simp only [mul_one,mul_zero,add_zero,one_pow,zero_pow (by decide : 2≠0)] at u0
    have ub := hmin x y hx
    let a : ℤ := t*v 0-s*v 1; let b : ℤ := x*v 1-y*v 0
    have v0 : x*a+s*b=v 0 := by dsimp [a,b]; linear_combination v 0*D
    have v1 : y*a+t*b=v 1 := by dsimp [a,b]; linear_combination v 1*D
    have R := E a b
    rw [show (x:ℝ)*a+s*b=v 0 by exact_mod_cast v0,show (y:ℝ)*a+t*b=v 1 by exact_mod_cast v1,he] at R
    have hpos : (0:ℝ) < (a:ℝ)^2+a*b+b^2 := pos_of_mul_pos_right (R ▸ hm) hc.le
    have one : (1:ℤ) ≤ a^2+a*b+b^2 := by
      exact_mod_cast (show (0:ℤ)<a^2+a*b+b^2 by exact_mod_cast hpos)
    have eqm : m=c := by
      nlinarith [mul_le_mul_of_nonneg_left
        (show (1:ℝ) ≤ (a:ℝ)^2+a*b+b^2 by exact_mod_cast one) hc.le]
    have e₁ := E 1 0; have e₂ := E 0 1; have e₃ := E 1 1
    dsimp [q] at e₁ e₂ e₃; norm_num at e₁ e₂ e₃
    have dR : (x:ℝ)*t-y*s=1 := by exact_mod_cast D
    have det' : 4*Y.det = 3*c^2 := by
      have B : 2*(Y 0 0*x*s+Y 0 1*(x*t+y*s)+Y 1 1*y*t)=c := by linear_combination e₃-e₁-e₂
      calc _ = 4*(Y 0 0*Y 1 1-(Y 0 1)^2)*((x:ℝ)*t-y*s)^2 := by rw [det,dR]; ring
           _ = 4*(q (Y 0 0) (Y 0 1) (Y 1 1) x y)*(q (Y 0 0) (Y 0 1) (Y 1 1) s t)-
               (2*(Y 0 0*x*s+Y 0 1*(x*t+y*s)+Y 1 1*y*t))^2 := by unfold q; ring
           _ = _ := by rw [B]; unfold q; nlinarith
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hY.det_pos).ne' (by positivity)]
    change m * _ = _; rw [eqm]
    have Hsq : (c*Real.sqrt 3)^2=(2*Real.sqrt Y.det)^2 := by rw [mul_pow,mul_pow,h3,hd]; nlinarith
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp Hsq

end MetaMathlibExt
