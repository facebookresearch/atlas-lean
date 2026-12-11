/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset
open scoped BigOperators

private lemma expZeros (n : ℕ) (l c x : Fin n → ℝ) (distinct : Function.Injective l)
    (sites : StrictMono x) (van : ∀ i, (∑ j, c j * exp (l j * x i)) = 0) : ∀ j,c j=0 := by
  induction n with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    let d := fun j : Fin n => l j.succ-l 0
    let F := fun t : ℝ => c 0+∑ j : Fin n,c j.succ*exp (d j*t)
    let G := fun t : ℝ => ∑ j : Fin n,(c j.succ*d j)*exp (d j*t)
    have normalized i : F (x i)=0 := by
      have e := congrArg (· * exp (-l 0*x i)) (van i)
      rw [sum_mul,Fin.sum_univ_succ] at e; simp only [zero_mul,mul_assoc,←exp_add] at e
      have ident j : l j*x i+ -l 0*x i=(l j-l 0)*x i := by ring
      simpa only [ident,sub_self,zero_mul,exp_zero,mul_one,d,F] using e
    have derivF t : HasDerivAt F (G t) t := by
      apply HasDerivAt.const_add; apply HasDerivAt.fun_sum; intro j _
      have h := (((hasDerivAt_id t).const_mul (d j)).exp).const_mul (c j.succ)
      convert h using 1 <;> first | rfl | (dsimp; ring)
    have cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (derivF t).continuousAt
    have roll (i : Fin n) : ∃ t∈Set.Ioo (x i.castSucc) (x i.succ),G t=0 :=
      exists_hasDerivAt_eq_zero (sites Fin.castSucc_lt_succ) cont.continuousOn
        ((normalized _).trans (normalized _).symm) (fun t _ => derivF t)
    choose z hz gz using roll
    have inc : StrictMono z := by
      intro i j lt
      have le : i.succ≤j.castSucc := lt
      exact (hz i).2.trans_le ((sites.monotone le).trans (hz j).1.le)
    have inj : Function.Injective d := fun i j h =>
      Fin.succ_injective _ (distinct (sub_left_inj.mp h))
    have tail (j : Fin n) : c j.succ=0 := by
      have or := mul_eq_zero.mp (ih d (fun j => c j.succ*d j) z inj inc gz j)
      exact or.resolve_right (sub_ne_zero.mpr (fun e => Fin.succ_ne_zero j (distinct e)))
    intro j; refine Fin.cases ?_ tail j
    have h := normalized 0; simpa [F,tail] using h

/-- **Fixed-width Gaussian translates interpolate arbitrary samples at any distinct sites.**
Take $n$ distinct real centers and one positive variance. At any $n$ strictly increasing
real sampling locations the values of a linear combination of their Gaussian kernels can
be prescribed arbitrarily: exactly one set of real weights realizes them. Thus a nonzero
combination cannot vanish at $n$ distinct locations. Both positive and negative weights
are allowed, and no uniform spacing condition is imposed on either list.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. The
zero-count and interpolation properties for a finite family of equal-variance Gaussian
translates at arbitrary ordered sites are proved here. -/
theorem gaussian_translate_interpolation (n : ℕ) (u x : Fin n → ℝ) (v : ℝ) (hv : 0 < v)
    (centers : Function.Injective u) (sites : StrictMono x) :
    let K := fun j t => exp (-((t-u j)^2)/(2*v))
    let sample := fun (c : Fin n → ℝ) (i : Fin n) => ∑ j,c j*K j (x i)
    (∀ c, (∀ i,sample c i=0) → ∀ j,c j=0) ∧
      ∀ y : Fin n → ℝ,∃! c,sample c=y := by
  classical
  intro K sample
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := {
    toFun := sample
    map_add' := fun a b => by funext i; simp [sample,add_mul,sum_add_distrib]
    map_smul' := fun r a => by funext i; simp [sample,mul_assoc,←mul_sum] }
  have zero c (z : ∀ i,sample c i=0) j : c j=0 := by
    let l := fun j => u j/v; let w := fun j => c j*exp (-(u j)^2/(2*v))
    have sep : Function.Injective l := fun i j e => centers ((div_left_inj₀ hv.ne').mp e)
    have kernel i k : K k (x i)=exp (-((x i)^2)/(2*v))*exp (-(u k)^2/(2*v))*exp (l k*x i) := by
      dsimp only [K,l]; rw [←exp_add,←exp_add]; congr 1; ring
    have h i : (∑ k,w k*exp (l k*x i))=0 := by
      apply mul_left_cancel₀ (exp_pos (-((x i)^2)/(2*v))).ne'; rw [mul_zero,mul_sum,←z i]
      apply sum_congr rfl; intro k _; rw [kernel]; dsimp only [w]; ring
    exact (mul_eq_zero.mp (expZeros n l w x sep sites h j)).resolve_right (exp_ne_zero _)
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro c z; funext j; exact zero c (fun i => congrFun z i) j))
  have sur := (LinearMap.injective_iff_surjective (f := L)).mp inj
  refine ⟨zero,fun y => ?_⟩; obtain ⟨c,e⟩ := sur y; exact ⟨c,e,fun d h => inj (h.trans e.symm)⟩

end MathlibExt.Probability
