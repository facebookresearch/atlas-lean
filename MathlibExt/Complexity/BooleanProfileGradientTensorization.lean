/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Probability.Hypercontractivity.BonamiTensorize
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open BooleanCube Finset Real WithLp
open scoped BigOperators

private noncomputable def size {m : ℕ} (a : ℝ) (v : Fin m → ℝ) := sqrt (a^2+∑ i,v i^2)
private noncomputable def grad {m : ℕ} (f : BoolCube m → ℝ) (x : BoolCube m) (i : Fin m) :=
  (f x-f (flipCoord x i))/2

private lemma midpoint {m : ℕ} (a b : ℝ) (v w : Fin m → ℝ) :
    size ((a+b)/2) (fun i => (v i+w i)/2) ≤ (size a v+size b w)/2 := by
  let vec (c : ℝ) (u : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) := toLp 2 (Fin.cons c u)
  have norm c u : ‖vec c u‖=size c u := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ]; simp [vec,size,Real.norm_eq_abs,sq_abs]
  have eq : vec ((a+b)/2) (fun i => (v i+w i)/2)=(1/2:ℝ) • (vec a v+vec b w) := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [vec] <;> ring
  rw [← norm,eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),← norm,← norm]
  linarith only [norm_add_le (vec a v) (vec b w)]

private lemma meanSplit {m : ℕ} (f : BoolCube (m + 1) → ℝ) :
    (𝔼 x,f x)=𝔼 x : BoolCube m,(f (Fin.cons false x)+f (Fin.cons true x))/2 := by
  open StatMech.Probability in
  rw [← bnt_uexp_eq_expect,bnt_uexp_cons_split,Fintype.sum_bool,bnt_uexp_eq_expect,
    bnt_uexp_eq_expect,← expect_add_distrib,expect_div]
  simp only [add_comm]

private lemma normSlice {m : ℕ} (f : BoolCube (m + 1) → ℝ) (U : ℝ → ℝ) (x : BoolCube m) (b : Bool) :
    let g := fun b y => f (Fin.cons b y)
    let d := (g false x-g true x)/2
    size (U (g b x)) (grad f (Fin.cons b x))=size (sqrt ((U (g b x))^2+d^2)) (grad (g b) x) := by
  intro g d
  have zero : flipCoord (Fin.cons b x) 0=Fin.cons (!b) x := by
    rw [flipCoord,Fin.cons_zero,Fin.update_cons_zero]
  have tail i : flipCoord (Fin.cons b x) i.succ=Fin.cons b (flipCoord x i) := by
    rw [flipCoord,flipCoord,Fin.cons_succ,Fin.cons_update]
  dsimp only [size]; rw [Fin.sum_univ_succ,sq_sqrt (by positivity)]; congr 1
  dsimp only [grad]; simp_rw [zero,tail]; cases b <;> simp [d,g] <;> ring

/-- **A two-point bound for a profile and a discrete gradient extends to every Boolean cube.**
Assume $U\ge0$ on $[0,1]$ and that the value of $U$ at every midpoint is bounded by
the average of $\sqrt{U(s)^2+d^2}$ at the endpoints, with $d$ half their difference.
Then $U(Ef)\le E\sqrt{U(f)^2+\sum_i (L_i f)^2}$ for every $[0,1]$-valued table $f$ on
the cube with uniform input, where $L_i f(x)=(f(x)-f(x^{\oplus i}))/2$ is the half-flip
difference. In O'Donnell's $\pm1$ encoding $L_i f(x)=x_i D_i f(x)$, so $(L_i f(x))^2=(D_i f(x))^2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.20, p. 374, which asks to derive the cube version of
Bobkov’s inequality from the one-bit case, stated on pp. 347–348. The induction is proved here
for any nonnegative profile satisfying the two-point estimate on the unit interval; the Gaussian
profile’s two-point inequality is not reproved. -/
theorem boolean_profile_gradient_tensorization (U : ℝ → ℝ)
    (pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ U t)
    (two : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, U ((a + b) / 2) ≤
      (sqrt ((U a) ^ 2 + ((a - b) / 2) ^ 2) + sqrt ((U b) ^ 2 + ((a - b) / 2) ^ 2)) / 2)
    (n : ℕ) (f : BoolCube n → ℝ) (rangeF : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    U (𝔼 x, f x) ≤ 𝔼 x, sqrt ((U (f x)) ^ 2 + ∑ i, ((f x - f (flipCoord x i)) / 2) ^ 2) := by
  change U (𝔼 x,f x)≤𝔼 x,size (U (f x)) (grad f x)
  induction n with
  | zero => simp [size,sqrt_sq_eq_abs,le_abs_self]
  | succ m ih =>
    let g (b : Bool) (x : BoolCube m) := f (Fin.cons b x)
    let F x := (g false x+g true x)/2
    have range x : F x∈Set.Icc (0:ℝ) 1 := by
      obtain ⟨l,u⟩ := rangeF (Fin.cons false x); obtain ⟨l',u'⟩ := rangeF (Fin.cons true x)
      dsimp [F,g]; constructor <;> linarith
    rw [meanSplit f,meanSplit (fun x => size (U (f x)) (grad f x))]
    apply (ih F range).trans; apply expect_le_expect; intro x _
    let d := (g false x-g true x)/2
    let a b := sqrt ((U (g b x))^2+d^2)
    have h : U (F x)≤(a false+a true)/2 := two _ (rangeF _) _ (rangeF _)
    have inc : size (U (F x)) (grad F x)≤size ((a false+a true)/2) (grad F x) := by
      dsimp only [size]; apply sqrt_le_sqrt; gcongr; exact pos _ (range x)
    have diff i : grad F x i=(grad (g false) x i+grad (g true) x i)/2 := by
      dsimp [grad,F]; ring
    apply inc.trans
    rw [show grad F x=fun i => (grad (g false) x i+grad (g true) x i)/2 from funext diff]
    apply (midpoint (a false) (a true) (grad (g false) x) (grad (g true) x)).trans_eq
    rw [normSlice f U x false,normSlice f U x true]

end MathlibExt.Complexity
