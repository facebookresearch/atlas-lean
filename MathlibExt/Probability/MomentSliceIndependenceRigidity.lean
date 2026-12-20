/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Independence under latent mixing with a pinned mean

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336,
[DOI](https://doi.org/10.1561/0400000010), §2.2.3, Theorem 2.21, p. 22. Vadhan discusses
independence of repeated readings. The criterion for all hidden laws at one mean is local.
-/

@[expose] public section

namespace MathlibExt.Probability.MomentSliceIndependenceRigidity
open Finset Filter
open scoped Topology

/-- **A pooled binary reading over latent classes.**
Multiply each finite class mass by its response probability and sum. For the joint
one-one cell use the conditional probability of that cell, not the product of the
two conditional success probabilities unless they are independent within the class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336,
[DOI](https://doi.org/10.1561/0400000010), §2.2.3, Theorem 2.21, p. 22. Vadhan discusses
averages of random indicators. This notation for pooled marginal and joint readings is local.
It is Mathlib's `dotProduct`, `p ⬝ᵥ a`. -/
abbrev pool {I : Type*} [Fintype I] (p a : I → ℝ) : ℝ := p ⬝ᵥ a

private theorem plane {I : Type*} [Fintype I] (s a : I → ℝ) (l r : I) (diff : s r ≠ s l)
    (flat : ∀ h : I → ℝ, (∑ i,h i)=0 → pool h s=0 → pool h a=0) :
    ∃ c k, ∀ i,a i=c+k*s i := by
  classical
  let k := (a r-a l)/(s r-s l)
  refine ⟨a l-k*s l,k,fun i ↦ ?_⟩
  let e := fun (j x : I) ↦ if x=j then (1:ℝ) else 0
  let H := fun x ↦ (s r-s l)*e i x-(s r-s i)*e l x-(s i-s l)*e r x
  have pair (b : I → ℝ) : pool H b=(s r-s l)*b i-(s r-s i)*b l-(s i-s l)*b r := by
    simp only [pool,dotProduct,H,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]; simp [e,ite_mul]
  have total : ∑ x,H x=0 := by
    simpa [pool,dotProduct] using (show pool H (fun _ ↦ 1)=0 by rw [pair]; ring)
  have h := flat H total (by rw [pair]; ring); rw [pair] at h
  dsimp [k]; field_simp [sub_ne_zero.mpr diff]; linear_combination h

/-- **Independence across all class mixtures with a fixed score mean forces one affine marginal.**
Give finitely many hidden classes real scores with at least two distinct values. A strictly
positive unit prior must have mean score zero. Write $a,b$ for two success probabilities
and $j$ for their joint one-one probability within each class; the identity below also
holds for unrestricted real readings. For every nonnegative unit prior with mean zero,
the pooled joint reading factors precisely in this situation: one marginal is $A+Ds$
at every class, and the joint reading minus $A$ times the other marginal is $Es$ at
every class, for constants $A,D,E$. Either marginal can play the affine role. No
within-class independence hypothesis is imposed; changing the prior need not leave
both marginal readings constant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336,
[DOI](https://doi.org/10.1561/0400000010), §2.2.3, Theorem 2.21, p. 22. Vadhan discusses
independent random indicators. The fixed-mean mixture criterion and the allowed joint residual
are proved here. -/
theorem criterion {I : Type*} [Fintype I] (s a b j p : I → ℝ) (l r : I) (levels : s r ≠ s l)
    (positive : ∀ i, 0 < p i) (unit : (∑ i, p i) = 1) (center : pool p s = 0) :
    let aligned := fun (f g : I → ℝ) ↦ ∃ A D E : ℝ,
      (∀ i,f i=A+D*s i) ∧ ∀ i,j i=A*g i+E*s i
    (∀ q : I → ℝ, (∀ i,0≤q i) → (∑ i,q i)=1 → pool q s=0 → pool q j=pool q a*pool q b) ↔
      aligned a b ∨ aligned b a := by
  classical
  intro aligned
  let tang := fun (h : I → ℝ) ↦ (∑ i,h i)=0 ∧ pool h s=0
  have line (h f : I → ℝ) (t : ℝ) : pool (fun i ↦ p i+t*h i) f=pool p f+t*pool h f := by
    change (p+t • h) ⬝ᵥ f=_; rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  have combine (q f : I → ℝ) (A D : ℝ) :
      pool q (fun i ↦ A+D*f i)=A*(∑ i,q i)+D*pool q f := by
    dsimp [pool,dotProduct]; rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro _ _; ring
  have suff {f g : I → ℝ} (z : aligned f g) (q : I → ℝ) (sm : ∑ i,q i=1) (sc : pool q s=0) :
      pool q j=pool q f*pool q g := by
    obtain ⟨A,D,E,m,k⟩ := z
    have fval : pool q f=A := by rw [funext m,combine,sm,sc]; ring
    rw [fval,funext k]; dsimp [pool,dotProduct]; rw [mul_sum]
    have id : (∑ i,q i*(A*g i+E*s i)) = (∑ i,A*(q i*g i))+E*pool q s := by
      dsimp only [pool,dotProduct]; rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro _ _; ring
    rw [id,sc]; ring
  constructor
  · intro all
    have base := all p (fun i ↦ (positive i).le) unit center
    have coeff (h : I → ℝ) (ht : tang h) : pool h a*pool h b=0 ∧
        pool h j=pool p a*pool h b+pool p b*pool h a := by
      have event : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,0<p i+t*h i := by
        apply eventually_all.mpr; intro i
        apply ContinuousAt.eventually_lt continuousAt_const (by fun_prop); simpa using positive i
      obtain ⟨ε,ep,safe⟩ := Metric.eventually_nhds_iff.mp event
      have law (t : ℝ) (lt : |t|<ε) :
          pool p j+t*pool h j=(pool p a+t*pool h a)*(pool p b+t*pool h b) := by
        have z := all (fun i ↦ p i+t*h i) (fun i ↦ (safe (by simpa [Real.dist_eq] using lt) i).le)
          (by rw [sum_add_distrib,← mul_sum,ht.1,unit]; ring) (by rw [line,ht.2,center]; ring)
        simpa only [line] using z
      let t := ε/2; have pt : 0<t := by dsimp [t]; linarith
      have lt : |t|<ε := by rw [abs_of_pos pt]; dsimp [t]; linarith
      have u := law t lt; have v := law (-t) (by simpa using lt)
      have h1 : t^2*(pool h a*pool h b)=0 := by linear_combination base-(u+v)/2
      have h2 : t*(pool h j-(pool p a*pool h b+pool p b*pool h a))=0 := by
        linear_combination (u-v)/2
      exact ⟨(mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ pt.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left pt.ne')⟩
    have build {f g : I → ℝ} (atBase : pool p j=pool p f*pool p g) (flat : ∀ h,tang h → pool h f=0)
        (res : ∀ h,tang h → pool h j=pool p f*pool h g) : aligned f g := by
      obtain ⟨A,D,af⟩ := plane s f l r levels (fun h m u ↦ flat h ⟨m,u⟩)
      have fp : pool p f=A := by rw [funext af,combine,unit,center]; ring
      let J := fun i ↦ j i-A*g i
      have gap (h) : pool h J=pool h j-A*pool h g := by
        dsimp [pool,dotProduct,J]; rw [mul_sum,←sum_sub_distrib]
        apply sum_congr rfl; intro _ _; ring
      obtain ⟨K,E,bj⟩ := plane s J l r levels (fun h m u ↦ by rw [gap,res h ⟨m,u⟩,fp,sub_self])
      have zero : K=0 := by
        have id := combine p s K E; rw [←funext bj,unit,center,gap,atBase,fp] at id
        linarith only [id]
      refine ⟨A,D,E,af,fun i ↦ ?_⟩; have v := bj i; dsimp [J] at v; linarith only [v,zero]
    by_cases fa : ∀ h,tang h → pool h a=0
    · left; apply build base fa; intro h th; have v := (coeff h th).2; rw [fa h th] at v; linarith
    · push Not at fa; obtain ⟨h,th,non⟩ := fa
      have hb := (mul_eq_zero.mp (coeff h th).1).resolve_left non
      have fb (v) (tv : tang v) : pool v b=0 := by
        have zz : tang (fun i ↦ h i+v i) := by
          refine ⟨by rw [sum_add_distrib,th.1,tv.1,zero_add],?_⟩
          change (∑ i,(h i+v i)*s i)=0
          simp only [add_mul,sum_add_distrib]; change pool h s+pool v s=0; rw [th.2,tv.2,zero_add]
        have lin (f) : pool (fun i ↦ h i+v i) f=pool h f+pool v f := by
          simp [pool,dotProduct,add_mul,sum_add_distrib]
        have e := (coeff _ zz).1; rw [lin,lin,hb,zero_add] at e
        by_contra bad; have va := (mul_eq_zero.mp (coeff v tv).1).resolve_right bad
        rw [va,add_zero] at e; exact (mul_ne_zero non bad) e
      right
      apply build (base.trans (mul_comm ..)) fb
      intro v tv
      have e := (coeff v tv).2
      rw [fb v tv] at e
      linarith
  · rintro (z|z) q _ sm sc
    · exact suff z q sm sc
    · rw [mul_comm]; exact suff z q sm sc

end MathlibExt.Probability.MomentSliceIndependenceRigidity
