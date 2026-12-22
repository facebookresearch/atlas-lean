/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **A diameter threshold characterizes uniform log-concavity of Gaussian mixtures.**
For a finite nonempty set of centers and common variance $v>0$, all nonzero nonnegative
mixtures are log-concave if and only if the squared center diameter is at most $4v$.
The log-density curvature equals the posterior variance of the centers divided by $v^2$
minus $1/v$. At the midpoint of any two centers, equal weighting of just those centers
attains the pair's squared half-distance as the posterior variance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.17(a), p. 372, concerns the standard Gaussian radial law.
The mixture log-curvature criterion and sharp separation threshold are proved here. -/
theorem gaussian_mixture_concavity_threshold {I : Type*} [Fintype I] [Nonempty I]
    (u : I → ℝ) (v : ℝ) (pv : 0 < v) :
    let k := fun x i => exp (-((x-u i)^2)/(2*v))
    let L := fun (p : I → ℝ) x => ∑ i,p i*k x i
    let ok := fun (p : I → ℝ) => (∀ i,0≤p i) ∧ ∃ i,0<p i
    let E := fun p x (f : I → ℝ) => (∑ i,p i*k x i*f i)/L p x
    (∀ p,ok p → ∀ x,deriv (deriv (fun t => log (L p t))) x=
      (E p x (fun i => u i^2)-(E p x u)^2)/v^2-1/v) ∧
      ((∀ p,ok p → ConcaveOn ℝ Set.univ (fun t => log (L p t))) ↔ ∀ i j,(u i-u j)^2≤4*v) := by
  classical
  intro k L ok E
  let H := fun (p f : I → ℝ) x => ∑ i,p i*k x i*f i
  have lp p (h : ok p) x : 0<L p x := by
    obtain ⟨j,jp⟩ := h.2
    exact sum_pos' (fun i _ => mul_nonneg (h.1 i) (exp_pos _).le) ⟨j,mem_univ _,
      mul_pos jp (exp_pos _)⟩
  have dk x i : HasDerivAt (fun t => k t i) (k x i*((u i-x)/v)) x := by
    apply (((((hasDerivAt_id x).sub_const (u i)).pow 2).neg.div_const (2*v)).exp).congr_deriv
    dsimp only [k,Pi.pow_apply,Pi.neg_apply,id_eq]; push_cast; ring
  have dh p f x : HasDerivAt (H p f) ((H p (fun i => u i*f i) x-x*H p f x)/v) x := by
    apply (HasDerivAt.fun_sum (u := univ) (fun i _ => ((dk x i).const_mul (p i)).mul_const (f
      i))).congr_deriv
    dsimp only [H]; simp_rw [mul_sum,←sum_sub_distrib,sum_div]; apply sum_congr rfl; intro i _; ring
  have dl p x : HasDerivAt (L p) ((H p u x-x*L p x)/v) x := by simpa [L,H] using dh p (fun _ => 1) x
  have first p (h : ok p) : deriv (fun t => log (L p t))=fun x => (E p x u-x)/v := by
    funext x; rw [((dl p x).log (lp p h x).ne').deriv]; dsimp only [E]
    field_simp [(lp p h x).ne']; rfl
  have second p (h : ok p) x : HasDerivAt (deriv (fun t => log (L p t)))
      ((E p x (fun i => u i^2)-(E p x u)^2)/v^2-1/v) x := by
    rw [first p h]
    apply ((((dh p u x).div (dl p x) (lp p h x).ne').sub (hasDerivAt_id x)).div_const v).congr_deriv
    dsimp only [E,H,Pi.div_apply,id_eq]; simp only [sq]; field_simp [(lp p h x).ne',pv.ne']; ring
  refine ⟨fun p h x => (second p h x).deriv,?_⟩
  obtain ⟨a,_,lo⟩ := exists_min_image univ u univ_nonempty
  obtain ⟨b,_,hi⟩ := exists_max_image univ u univ_nonempty
  constructor
  · intro all i j
    let p := fun z => (if z=i then (1:ℝ) else 0)+(if z=j then 1 else 0)
    have h : ok p := ⟨fun z => by dsimp [p]; split_ifs <;> simp_all,⟨i,
      by dsimp [p]; split_ifs <;> simp_all⟩⟩
    let x := (u i+u j)/2
    have same : k x j=k x i := by dsimp [k,x]; congr 1; ring
    have sum (f : I → ℝ) : (∑ z,p z*k x z*f z)=k x i*(f i+f j) := by
      dsimp only [p]; simp [add_mul,sum_add_distrib,ite_mul,same]; ring
    have mass : L p x=k x i*2 := by simpa only [L,mul_one,one_add_one_eq_two] using sum (fun _ => 1)
    have post f : E p x f=(f i+f j)/2 := by
      dsimp only [E]; rw [sum,mass]; field_simp [show k x i≠0 from (exp_pos _).ne']
    have anti : Antitone (deriv (fun t => log (L p t))) := by
      intro x y le
      exact (all p h).antitoneOn_deriv (fun t _ => ((dl p t).log (lp p h t).ne').differentiableAt)
        trivial trivial le
    have e := anti.deriv_nonpos (x := x); rw [(second p h x).deriv,post,post] at e
    have z := (div_le_iff₀ (sq_pos_of_pos pv)).mp (sub_nonpos.mp e); field_simp [pv.ne'] at z
    nlinarith only [z]
  · intro diam p h
    apply concaveOn_univ_of_deriv2_nonpos (fun x => ((dl p x).log (lp p h x).ne').differentiableAt)
      (fun x => (second p h x).differentiableAt)
    intro x; change deriv (deriv (fun t => log (L p t))) x≤0; rw [(second p h x).deriv]
    let w := fun i => p i*k x i/L p x
    have sumW : (∑ i,w i)=1 := by dsimp only [w]; rw [←sum_div,div_self (lp p h x).ne']
    have avg f : E p x f=∑ i,w i*f i := by
      dsimp only [E,w]; rw [sum_div]; apply sum_congr rfl; intro i _; ring
    have wn i : 0≤w i := div_nonneg (mul_nonneg (h.1 i) (exp_pos _).le) (lp p h x).le
    have bd := sum_nonneg (s := univ) (fun i _ => mul_nonneg (wn i) (mul_nonneg (sub_nonneg.mpr (lo
      i (mem_univ _))) (sub_nonneg.mpr (hi i (mem_univ _)))))
    change 0≤∑ i,w i*((u i-u a)*(u b-u i)) at bd
    have cell i : w i*((u i-u a)*(u b-u i))=(u b+u a)*(w i*u i)-w i*(u i^2)-w i*(u a*u b) := by ring
    simp_rw [cell,sum_sub_distrib,←mul_sum,←sum_mul,sumW,one_mul] at bd
    rw [avg,avg]; apply sub_nonpos.mpr; apply (div_le_iff₀ (sq_pos_of_pos pv)).mpr
    rw [show 1/v*v^2=v by field_simp]; nlinarith only [bd,sq_nonneg (2*(∑ i,w i*u i)-(u a+u b)),
      diam a b]

end MathlibExt.Probability
