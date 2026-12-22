/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Recognizing a quadratic ideal from a triangular integral lattice -/

namespace MetaMathlibExt
open NumberField Matrix
open scoped NumberField Matrix

/-- **Three divisibility conditions detect ideals among triangular quadratic lattices.**
Let $K$ be a number field whose ring of integers has the integral basis $(1,\omega)$, and let
$n$, $m$, $c$ be integers, of any sign and possibly zero. Let $M=[n,c+m\omega]$ be the set of
$nk+(c+m\omega)l$ with $k, l \in \mathbb{Z}$; this covers every $\mathbb{Z}$-module of this
triangular shape, of rank $2$, $1$ or $0$, the zero module included. Then $M$ is an ideal exactly
when $m\mid n$, $c=mb$ for an integer $b$, and $n\mid mN(b+\omega)$, where $N$ is the norm to
$\mathbb{Z}$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant/ant1-6.pdf),
§3.2, Proposition 3.7, p. 32. The source treats nonzero modules; the zero module is an extension
proved here. -/
public theorem triangular_quadratic_lattice_is_ideal_iff {K : Type*} [Field K] [NumberField K]
    (e : Module.Basis (Fin 2) ℤ (𝓞 K)) (h0 : e 0 = 1) (ω : 𝓞 K) (h1 : e 1 = ω)
    (n m c : ℤ) (M : Submodule ℤ (𝓞 K))
    (hM : ∀ z, z ∈ M ↔ ∃ k l : ℤ, z = (n * k + c * l : ℤ) + (m * l : ℤ) * ω) :
    (∃ I : Ideal (𝓞 K), ∀ z, z ∈ I ↔ z ∈ M) ↔
      m ∣ n ∧ ∃ b : ℤ, c = m * b ∧ n ∣ m * Algebra.norm ℤ ((b : 𝓞 K) + ω) := by
  let v (x y : ℤ) := (x:𝓞 K) + y*ω
  have rv (x y : ℤ) : e.repr (v x y) = x • Finsupp.single 0 1 + y • Finsupp.single 1 1 := by
    have E : v x y = x • e 0 + y • e 1 := by simp [v,h0,h1,zsmul_eq_mul]
    rw [E,map_add,map_zsmul,map_zsmul,e.repr_self,e.repr_self]
  have inj {x y u t : ℤ} (H : v x y=v u t) : x=u ∧ y=t := by
    have E := congrArg e.repr H; rw [rv,rv] at E
    constructor <;> first | simpa using DFunLike.congr_fun E 0 | simpa using DFunLike.congr_fun E 1
  have decomp (z : 𝓞 K) : v (e.repr z 0) (e.repr z 1)=z := by
    simpa [Fin.sum_univ_two,v,h0,h1,zsmul_eq_mul] using e.sum_repr z
  let A := e.repr (ω^2) 0; let B := e.repr (ω^2) 1
  have hw : ω^2=v A B := (decomp _).symm
  have mulW (x y : ℤ) : ω*v x y=v (A*y) (x+B*y) := by
    dsimp [v]; push_cast; dsimp [v] at hw; linear_combination (y:𝓞 K)*hw
  have normW (b : ℤ) : Algebra.norm ℤ ((b:𝓞 K)+ω)=b*(b+B)-A := by
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![b,A;1,b+B]
    have eq0 : ((b:𝓞 K)+ω)*e 0=v b 1 := by simp [h0,v]
    have eq1 : ((b:𝓞 K)+ω)*e 1=v A (b+B) := by
      rw [h1]; dsimp [v] at hw ⊢; push_cast; linear_combination hw
    have H : Algebra.leftMulMatrix e ((b:𝓞 K)+ω)=D := by
      ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul]; fin_cases i <;> fin_cases j <;>
        simp [eq0,eq1,rv,D]
    rw [Algebra.norm_eq_matrix_det e,H,det_fin_two]; simp [D]
  have mem (x y : ℤ) : v x y ∈ M ↔ ∃ k l : ℤ, x=n*k+c*l ∧ y=m*l := by
    rw [hM]; constructor
    · rintro ⟨k,l,H⟩; exact ⟨k,l,inj (by simpa [v] using H)⟩
    · rintro ⟨k,l,rfl,rfl⟩; exact ⟨k,l,rfl⟩
  constructor
  · rintro ⟨I,eq⟩
    have cl {x y : ℤ} (H : v x y ∈ M) := (eq _).mp (I.mul_mem_left ω ((eq _).mpr H))
    have u := cl ((mem n 0).mpr ⟨1,0,by simp⟩)
    have t := cl ((mem c m).mpr ⟨0,1,by simp⟩)
    rw [mulW,mem] at u t
    obtain ⟨_,j,_,J⟩ := u; obtain ⟨k,l,L,G⟩ := t
    have J' : n=m*j := by simpa using J
    let b := l-B
    have C : c=m*b := by dsimp [b]; linear_combination G
    refine ⟨⟨j,J'⟩,b,C, -k,?_⟩; rw [normW]; rw [C] at L; dsimp [b] at L ⊢
    linear_combination -L
  · rintro ⟨⟨j,J⟩,b,C,⟨d,D⟩⟩; rw [normW] at D
    have cl {z : 𝓞 K} (H : z ∈ M) : ω*z ∈ M := by
      obtain ⟨k,l,E⟩ := (hM _).mp H; change z=v (n*k+c*l) (m*l) at E
      rw [E,mulW,mem]; refine ⟨-b*k-d*l,j*k+(b+B)*l,?_,?_⟩
      · rw [C]; linear_combination (b*k)*J-l*D
      · rw [C]; linear_combination k*J
    refine ⟨{ toAddSubmonoid := M.toAddSubmonoid
              smul_mem' := ?_ },fun _ ↦ Iff.rfl⟩
    intro a z hz
    change a*z ∈ M; rw [← decomp a]; dsimp [v]; rw [add_mul,mul_assoc]
    simpa only [zsmul_eq_mul] using M.add_mem (M.smul_mem (e.repr a 0) hz)
      (M.smul_mem (e.repr a 1) (cl hz))

end MetaMathlibExt
