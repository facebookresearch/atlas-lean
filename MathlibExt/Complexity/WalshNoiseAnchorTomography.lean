/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Noisy samples at selected anchors identify a cube table exactly level by level.**
In dimension $n$ sample at $n+1$ distinct rates at each of a fixed set of cube sites. Two
real tables give the same observations exactly when every homogeneous part of their difference
vanishes at every sampled site. All tables can be identified precisely when the evaluations
of the characters at those sites have trivial kernel separately at each degree.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the Walsh expansion of a noisy table. The
exact observability criterion for arbitrary anchor sites at n+1 distinct rates, in terms of
injectivity of each level evaluation matrix, is proved here. -/
theorem walsh_noise_anchor_tomography {n : ℕ} (r : Fin (n + 1) → ℝ)
    (distinct : Function.Injective r)
    (A : Finset (BoolCube n)) :
    let lvl := fun j : Fin (n+1) => (univ : Finset (Finset (Fin n))).filter fun S => S.card=j.val
    let V := fun (j : Fin (n+1)) (c : Finset (Fin n) → ℝ) x => ∑ S∈lvl j,c S*cubeChi n S x
    let obs := fun (f g : BoolCube n → ℝ) => ∀ x∈A,∀ k,boolNoiseOp (r k) f x=boolNoiseOp (r k) g x
    (∀ f g,obs f g ↔ ∀ j x,x∈A → V j (boolFourierCoeff n (fun y => f y-g y)) x=0) ∧
      ((∀ f g,obs f g → f=g) ↔ ∀ j c,(∀ x∈A,V j c x=0) → ∀ S∈lvl j,c S=0) := by
  classical
  intro lvl V obs
  let rank := fun S : Finset (Fin n) =>
    (⟨S.card,by have := S.card_le_univ; simp at this; omega⟩ : Fin (n+1))
  have parts (f : BoolCube n → ℝ) t x : boolNoiseOp t f x=
      ∑ j : Fin (n+1),t^j.val*V j (boolFourierCoeff n f) x := by
    rw [boolNoiseOp_eq_sum]; dsimp only [V,lvl]; simp_rw [mul_sum,sum_filter]; rw [sum_comm]
    apply sum_congr rfl; intro S _
    have cond j : S.card=j.val ↔ j=rank S := ⟨fun e => Fin.ext e.symm,fun e => e ▸ rfl⟩
    simp only [cond]; simp [rank,mul_assoc]
  have diff f g j x : V j (boolFourierCoeff n (fun y => f y-g y)) x=
      V j (boolFourierCoeff n f) x-V j (boolFourierCoeff n g) x := by
    simp only [V,boolFourierCoeff_sub,sub_mul,sum_sub_distrib]
  have equiv f g : obs f g ↔ ∀ j x,x∈A → V j (boolFourierCoeff n (fun y => f y-g y)) x=0 := by
    constructor
    · intro matchAt j x hx
      have zero := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero distinct (v := fun l =>
        V l (boolFourierCoeff n (fun y => f y-g y)) x) (fun i => by
        simp_rw [diff,mul_sub,sum_sub_distrib,←parts]; exact sub_eq_zero.mpr (matchAt x hx i))
      exact congrFun zero j
    · intro e x hx k; rw [parts,parts]; exact sum_congr rfl (fun j _ => by
        have z := e j x hx; rw [diff] at z; rw [sub_eq_zero.mp z])
  refine ⟨equiv,⟨?_,?_⟩⟩
  · intro ident j c vanish
    let a := fun S => if S∈lvl j then c S else 0
    let f := fun x => ∑ S,a S*cubeChi n S x
    have coeff S : boolFourierCoeff n f S=a S := boolFourierCoeff_sum_mul_cubeChi a S
    have data : obs f 0 := (equiv ..).mpr (by
      intro l x hx; simp only [Pi.zero_apply,sub_zero, V,coeff]; by_cases same : l=j
      · subst l
        exact (sum_congr rfl (fun S hs => by rw [show a S=c S from ite_eq_left hs])).trans
          (vanish x hx)
      · apply sum_eq_zero; intro S hS
        have no : S∉lvl j := fun h =>
          same (Fin.ext ((mem_filter.mp hS).2.symm.trans (mem_filter.mp h).2))
        simp [a,no])
    intro S hs; have z := coeff S; rw [ident f 0 data] at z
    simpa [a,hs,boolFourierCoeff_eq_expect] using z.symm
  · intro each f g data; apply boolFourierCoeff_injective; funext S
    let j := rank S; have mem : S∈lvl j := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have e := each j _ ((equiv f g).mp data j) S mem; rwa [boolFourierCoeff_sub,sub_eq_zero] at e

end BooleanCube
