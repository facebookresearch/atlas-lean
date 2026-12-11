/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Filter Finset
open scoped BigOperators Topology

/-- **Sign symmetrization has an exact fourth-moment deficit at the sharp universal attenuation.**
Let $0\le c\le1$. For every centered finite real random variable $X$ and independent fair
sign $e$, the fourth moment of $a+c eX$ is at most that of $a+X$ for every real shift $a$
exactly when $3(1-c^2)(1-c^4)\ge2$. It suffices to demand this comparison for centered
laws on two points. More precisely, put $A=6(1-c^2)$ and $B=1-c^4$. The deficit times $A$
is $4(E X^2)^2+(AB-4)E X^4$ plus the variance of $A aX+2X^2$. The fourth moment on the
sign side averages over both signs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.15(a–b), p. 316, asks about fourth-moment comparison after
independent sign multiplication. The exact translated moment deficit, including its strictly
positive variance-dependent floor at the universal critical attenuation and the necessity of the
bound already for centered two-point laws, is proved here. -/
theorem sharp_quartic_sign_symmetrization (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    let loss := fun a x : ℝ => (a+x)^4-((a+c*x)^4+(a-c*x)^4)/2
    let ok := fun (I : Type) [Fintype I] => ∀ (w X : I → ℝ), (∀ i,0≤w i) →
      (∑ i,w i)=1 → (∑ i,w i*X i)=0 → ∀ a,0≤∑ i,w i*loss a (X i)
    ((∀ (I : Type) [Fintype I],ok I) ↔ 2≤3*(1-c^2)*(1-c^4)) ∧
      (ok Bool ↔ 2≤3*(1-c^2)*(1-c^4)) ∧ ∀ (I : Type) [Fintype I] (w X : I → ℝ),
        (∑ i,w i)=1 → (∑ i,w i*X i)=0 → ∀ a : ℝ,
        let A := 6*(1-c^2); let B := 1-c^4; let v := ∑ i,w i*(X i)^2
        A*(∑ i,w i*loss a (X i))=4*v^2+(A*B-4)*(∑ i,w i*(X i)^4)+
          ∑ i,w i*(A*a*X i+2*(X i)^2-2*v)^2 := by
  classical
  intro loss ok
  let A := 6*(1-c^2); let B := 1-c^4
  have posA : 0≤A := by
    dsimp only [A]; nlinarith only [sq_nonneg (1-c),
      mul_nonneg (sub_nonneg.mpr hc.2) (add_nonneg zero_le_one hc.1)]
  have posB : 0≤B := by dsimp only [B]; exact sub_nonneg.mpr (pow_le_one₀ hc.1 hc.2)
  have expansion a x : loss a x=4*a^3*x+x^2*(A*a^2+4*a*x+B*x^2) := by dsimp [loss,A,B]; ring
  have sufficient (cond : 2≤3*(1-c^2)*(1-c^4)) (I : Type) [Fintype I] : ok I := by
    intro w X nn _ centered a
    have ab : 4≤A*B := by dsimp [A,B]; linarith only [cond]
    have pa : 0<A := lt_of_le_of_ne posA (fun e => by rw [←e,zero_mul] at ab; linarith)
    have quadratic x : 0≤A*a^2+4*a*x+B*x^2 := by
      apply nonneg_of_mul_nonneg_right (a := A) _ pa
      nlinarith only [sq_nonneg (A*a+2*x),mul_nonneg (sub_nonneg.mpr ab) (sq_nonneg x)]
    have id i : w i*loss a (X i)=(4*a^3)*(w i*X i)+w i*((X i)^2*(A*a^2+4*a*X i+B*(X i)^2)) := by
      rw [expansion]; ring
    simp_rw [id,sum_add_distrib,←mul_sum,centered,mul_zero,zero_add]
    exact sum_nonneg fun i _ => mul_nonneg (nn i) (mul_nonneg (sq_nonneg _) (quadratic _))
  have necessary (all : ok Bool) : 2≤3*(1-c^2)*(1-c^4) := by
    have test a (t : ℝ) (pt : 0<t) : 0≤A*a^2-4*a+B+t*(A*a^2+4*a*t+B*t^2) := by
      let w := fun b : Bool => if b then t/(1+t) else 1/(1+t)
      let X := fun b : Bool => if b then (-1:ℝ) else t
      have h := all w X (fun b => by cases b <;> dsimp [w] <;> positivity)
        (by simp [w]; field_simp; ring) (by simp [w,X]; ring) a
      simp [w,X,expansion] at h
      have pp : 0<1+t := by linarith only [pt]
      apply nonneg_of_mul_nonneg_right (a := t) _ pt
      field_simp [pp.ne'] at h; linarith only [h]
    have lim a : 0≤A*a^2-4*a+B := by
      let F := fun t : ℝ => A*a^2-4*a+B+t*(A*a^2+4*a*t+B*t^2)
      have cont : Continuous F := by dsimp [F]; fun_prop
      have limit : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
        cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have nn : ∀ᶠ t in 𝓝[>] (0:ℝ),0≤F t := Filter.mem_of_superset self_mem_nhdsWithin
        (fun t ht => test a t ht)
      simpa [F] using (ge_of_tendsto limit nn)
    have pb : 0<B := lt_of_le_of_ne posB (fun e => by
      have h := lim 1; have c1 : c=1 := by
        apply le_antisymm hc.2; by_contra! lt
        have h4 := pow_lt_one₀ hc.1 lt (by decide : 4≠0); dsimp only [B] at e; linarith only [e,h4]
      dsimp [A,B] at h; rw [c1] at h; norm_num at h)
    have h := lim (B/2); have bound : 0≤(A*B-4)*B := by linarith only [h]
    have z := nonneg_of_mul_nonneg_left bound pb; dsimp [A,B] at z; linarith only [z]
  refine ⟨⟨fun h => necessary (h Bool),sufficient⟩,⟨necessary,fun h => sufficient h Bool⟩,?_⟩
  intro I inst w X mass center a A' B' v
  have id i : A'*(w i*loss a (X i))-(A'*B'-4)*(w i*(X i)^4)-
      w i*(A'*a*X i+2*(X i)^2-2*v)^2=
      (4*A'*a^3+4*A'*a*v)*(w i*X i)+8*v*(w i*(X i)^2)-4*v^2*w i := by
    rw [expansion]; change A*(_*_)-(A*B-4)*_-_*(_+_-_)^2=_
    dsimp only [A',B']; dsimp only [A,B]; ring
  have total := sum_congr (s₁ := univ) rfl (fun i _ => id i)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,center,mass,
    mul_zero,zero_add,mul_one] at total
  change _-_-_=8*v*v-4*v^2 at total; linarith only [total]

end MathlibExt.Probability
