/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **All deleted regression slopes retain centered responses away from the predictor mean.**
Use positive weights summing to one on finitely many sites, at least three, and one known predictor.
After each single site is removed, record the scalar least-squares slope with an intercept, not the
fitted
values or intercept. Assume every surviving predictor scatter is positive. Two response
tables give the same slopes exactly when their centered responses agree at every site
whose predictor differs from its full mean. Thus if no predictor equals that mean, only
a common additive constant is lost.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.8, p. 236, asks for an orthogonal decomposition on a product
space. The information retained by scalar deleted-slope readings for a weighted line is proved
here. -/
theorem deleted_slope_deck {I : Type*} [Fintype I] [DecidableEq I] (w x y z : I → ℝ)
    (pw : ∀ i, 0 < w i) (sw : ∑ i, w i = 1) (many : 3 ≤ Fintype.card I) :
    let m := fun (f : I → ℝ) => ∑ i,w i*f i
    let L := fun (f : I → ℝ) i => ∑ j∈univ.erase i,w j*f j
    let N := fun f i => (∑ j∈univ.erase i,w j)*L (fun j => x j*f j) i-L x i*L f i
    let b := fun f i => N f i/N x i
    (∀ i,0<N x i) → ((b y=b z ↔ ∀ i,x i≠m x → y i-m y=z i-m z) ∧
      ((∀ i,x i≠m x) → (b y=b z ↔ ∃ c : ℝ,∀ i,y i=z i+c))) := by
  classical
  intro m L N b good
  let K := fun f => m (fun j => x j*f j)-m x*m f
  have row f i : N f i=(1-w i)*K f-w i*(x i-m x)*(f i-m f) := by
    have rem (g : I → ℝ) : L g i=m g-w i*g i := by
      have e := sum_erase_add univ (fun j => w j*g j) (mem_univ i); linarith only [e]
    have mass := sum_erase_add univ w (mem_univ i); rw [sw] at mass
    have v : (∑ j∈univ.erase i,w j)=1-w i := by linarith only [mass]
    dsimp only [N,K]; rw [v,rem,rem,rem]; ring
  have total f : (∑ i,N f i)=((Fintype.card I:ℝ)-2)*K f := by
    have cent : (∑ i,w i*(x i-m x)*(f i-m f))=K f := by
      have expand i : w i*(x i-m x)*(f i-m f)=
          w i*(x i*f i)-w i*x i*m f-w i*f i*m x+w i*(m x*m f) := by ring
      simp_rw [expand,sum_add_distrib,sum_sub_distrib,←sum_mul,sw]
      dsimp only [K,m]; ring
    simp_rw [row,sum_sub_distrib,←sum_mul,cent,sum_sub_distrib,sw]; simp; ring
  have iff' : b y=b z ↔ ∀ i,x i≠m x → y i-m y=z i-m z := by
    constructor
    · intro eq; have same i := (div_left_inj₀ (good i).ne').mp (congrFun eq i)
      have vcard : 3≤(Fintype.card I:ℝ) := by exact_mod_cast many
      have h : (Fintype.card I:ℝ)-2≠0 := by linarith only [vcard]
      have kz := mul_left_cancel₀ h (show ((Fintype.card I:ℝ)-2)*K y=((Fintype.card I:ℝ)-2)*K z by
        rw [←total y,←total z]; exact sum_congr rfl (fun i _ => same i))
      intro i ne; have v := same i; rw [row,row,kz] at v
      apply mul_left_cancel₀ (mul_ne_zero (pw i).ne' (sub_ne_zero.mpr ne)); linarith only [v]
    · intro eq
      have cancel i : (x i-m x)*(y i-m y)=(x i-m x)*(z i-m z) := by
        by_cases same : x i=m x
        · rw [same,sub_self,zero_mul,zero_mul]
        · rw [eq i same]
      have diff f : (∑ i,w i*((x i-m x)*(f i-m f)))=K f := by
        have h i : w i*((x i-m x)*(f i-m f))=w i*(x i*f i)-w i*x i*m f-
            w i*f i*m x+w i*(m x*m f) := by ring
        simp_rw [h,sum_add_distrib,sum_sub_distrib,←sum_mul,sw]; dsimp only [K,m]; ring
      have kz : K y=K z := by rw [←diff y,←diff z]; exact sum_congr rfl (fun i _ => by rw [cancel])
      funext i; dsimp only [b]; rw [row y,row z,kz,mul_assoc (w i),mul_assoc (w i),cancel]
  refine ⟨iff',fun all => ⟨?_,?_⟩⟩
  · intro eq; exact ⟨m y-m z,fun i => by linarith only [iff'.mp eq i (all i)]⟩
  · rintro ⟨c,h⟩; have mean : m y=m z+c := by
      dsimp only [m]; simp_rw [h,mul_add,sum_add_distrib,←sum_mul,sw,one_mul]
    apply iff'.mpr; intro i _; rw [h i,mean]; ring

end MathlibExt.Probability
