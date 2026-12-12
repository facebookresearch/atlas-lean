/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

/-!
# Integral conjugacy and a common denominator

Take the integral span of every translate of the standard basis. With bounded denominators
this stable module embeds in a finite free integral module. Its integral basis is a rational
basis, and the actions of a group element and its inverse on it are both integral.
-/

namespace MathlibExt.NumberTheory
open Matrix Module Submodule
open scoped MatrixGroups nonZeroDivisors

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
private abbrev castM {n} (A : Mat n ℤ) := A.map (Int.castRingHom ℚ)
private lemma clearMatrix {n} (A : Mat n ℚ) :
    ∃ d : ℤ, d≠0 ∧ ∃ B : Mat n ℤ, castM B=(d:ℚ) • A := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : Fin n × Fin n ↦ A ij.1 ij.2)
  choose f hf using h
  refine ⟨d.val,nonZeroDivisors.ne_zero d.prop,fun i j ↦ f (i,j),?_⟩
  ext i j; change (f (i,j):ℚ)=(d.val:ℚ)*A i j
  have H := hf (i,j); change (f (i,j):ℚ)=d.val • A i j at H
  simpa only [zsmul_eq_mul] using H

private lemma stableBasis {n : ℕ} (G : Subgroup (GL (Fin n) ℚ)) (d : ℤ) (hd : d ≠ 0)
    (bound : ∀ g ∈ G, ∀ i j, ∃ z : ℤ, (z : ℚ) = d * g i j) :
    ∃ P : GL (Fin n) ℚ, ∀ g ∈ G, ∃ A : Mat n ℤ, castM A=(P⁻¹*g*P).val := by
  classical
  let orb := {v : Fin n → ℚ | ∃ g ∈ G, ∃ j, v=fun i ↦ g i j}
  let L := span ℤ orb
  let std := Pi.basisFun ℚ (Fin n)
  have gens (j : Fin n) : std j∈L := subset_span ⟨1,G.one_mem,j,by
    funext i; simp [std,Pi.single_apply,Matrix.one_apply,eq_comm]⟩
  let den : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) :=
    { toFun := fun x i ↦ (x i:ℚ)/d
      map_add' := by intro x y; ext i; simp [add_div]
      map_smul' := by intro r x; ext i; simp; ring }
  have le : L≤den.range := by
    apply span_le.mpr; rintro v ⟨g,hg,j,rfl⟩
    choose f hf using fun i ↦ bound g hg i j
    refine ⟨f,?_⟩; funext i; change (f i:ℚ)/d=g i j
    rw [hf,mul_div_cancel_left₀ _ (by exact_mod_cast hd)]
  let : Module.Finite ℤ L := Module.Finite.of_injective (inclusion le) (inclusion_injective le)
  let B := Module.Free.chooseBasis ℤ L
  let W := fun j ↦ (B j).val
  have li : LinearIndependent ℚ W := (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    (B.linearIndependent.map' L.subtype (ker_subtype _))
  have full : ⊤ ≤ span ℚ (Set.range W) := by
    rw [← std.span_eq]; apply span_le.mpr; rintro _ ⟨j,rfl⟩
    have z := B.sum_repr (⟨std j,gens j⟩ : L)
    have eq := congrArg L.subtype z
    rw [map_sum] at eq; rw [← show (∑ k, L.subtype (B.repr ⟨std j,gens j⟩ k • B k))=std j from eq]
    apply sum_mem; intro k _; rw [map_smul,← Int.cast_smul_eq_zsmul ℚ]
    exact smul_mem _ _ (subset_span ⟨k,rfl⟩)
  let V := Basis.mk li full
  let e := V.indexEquiv std
  let v := V.reindex e; let b := B.reindex e
  have ev (j) : v j=(b j).val := by simp [v,b,V,W,Basis.coe_mk]
  let P : (Mat n ℚ)ˣ := ⟨std.toMatrix v,v.toMatrix std,std.toMatrix_mul_toMatrix_flip v,
    v.toMatrix_mul_toMatrix_flip std⟩
  have pv (i j) : P.val i j=(b j).val i := by simp [P,std,Basis.toMatrix_apply,ev]
  have stable (g : GL (Fin n) ℚ) (hg : g∈G) (y : Fin n → ℚ) (hy : y∈L) : g.val *ᵥ y∈L := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h,hh,j,rfl⟩ := hy
      exact subset_span ⟨g*h,G.mul_mem hg hh,j,by funext i; rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [mulVec_add]; exact L.add_mem hu hv
    | smul a u _ hu => rw [mulVec_smul]; exact L.smul_mem _ hu
  refine ⟨P,fun g hg ↦ ?_⟩
  let y (j) : L := ⟨g.val *ᵥ (b j).val,stable g hg _ (b j).prop⟩
  let A : Mat n ℤ := fun i j ↦ b.repr (y j) i
  have eq : P.val*castM A=g.val*P.val := by
    ext i j
    have Z := congrArg (fun z : L ↦ z.val i) (b.sum_repr (y j))
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,zsmul_eq_mul] at Z
    change (∑ k, (b.repr (y j) k:ℚ)*(b k).val i)=(g.val *ᵥ (b j).val) i at Z
    have ae (u v) : (castM A) u v=(b.repr (y v) u : ℚ) := rfl
    simp only [Matrix.mul_apply,pv,ae]
    simpa only [Matrix.mulVec,dotProduct,mul_comm] using Z
  refine ⟨A,?_⟩; change _=(↑P⁻¹:Mat n ℚ)*g.val*P.val
  rw [mul_assoc,← eq,← mul_assoc,Units.inv_mul,one_mul]

/-- **A rational matrix group is integrally conjugate exactly when its denominators are bounded.**
One rational change of basis puts the whole group inside the image of the integral
invertible matrices if and only if a single positive integer clears all matrix entries
of all its elements. There is no finite generation assumption on the group.

Source: Keith Conrad, *Modules over a PID*, Theorem 3.5, pp. 9–10,
<https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf>.
This is the specialization to the integers and the rationals. -/
public theorem bounded_denominator_integral_conjugacy {n : ℕ} (G : Subgroup (GL (Fin n) ℚ)) :
    (∃ P : GL (Fin n) ℚ, ∀ g ∈ G, ∃ A : GL (Fin n) ℤ,
      P⁻¹*g*P=GeneralLinearGroup.map (Int.castRingHom ℚ) A) ↔
    ∃ d : ℤ, 0<d ∧ ∀ g ∈ G, ∀ i j, ∃ z : ℤ, (z : ℚ) = d * g i j := by
  classical
  constructor
  · rintro ⟨P,conj⟩
    obtain ⟨b,hb,B,eB⟩ := clearMatrix P.val
    obtain ⟨c,hc,C,eC⟩ := clearMatrix P⁻¹.val
    let k := b*c; refine ⟨k*k,mul_self_pos.mpr (mul_ne_zero hb hc),?_⟩
    intro g hg i j; obtain ⟨A,ha⟩ := conj g hg
    have eq : P.val*castM A.val*(P⁻¹).val=g.val := by
      change (P * GeneralLinearGroup.map (Int.castRingHom ℚ) A * P⁻¹).val=_
      rw [← ha]; simp [mul_assoc]
    have e : castM (B*A.val*C)=(k:ℚ) • g.val := by
      simp only [castM,Matrix.map_mul] at eB eC ⊢
      rw [eB,eC,smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,eq,smul_smul]; simp [k,mul_comm]
    refine ⟨k*(B*A.val*C) i j,?_⟩; push_cast; change (k:ℚ)*(castM (B*A.val*C) i j)=_
    rw [e]; simp [mul_assoc]
  · rintro ⟨d,pos,bound⟩; obtain ⟨P,h⟩ := stableBasis G d pos.ne' bound
    refine ⟨P,fun g hg ↦ ?_⟩
    obtain ⟨A,ha⟩ := h g hg; obtain ⟨B,hb⟩ := h g⁻¹ (G.inv_mem hg)
    have inv {M N : Mat n ℤ} (eq : castM M*castM N=1) : M*N=1 := by
      have h : castM (M*N)=castM 1 := by
        change (Int.castRingHom ℚ).mapMatrix (M*N)=(Int.castRingHom ℚ).mapMatrix 1
        rw [map_mul,map_one]; exact eq
      ext i j; exact Int.cast_injective (α := ℚ) (congrArg (fun X : Mat n ℚ ↦ X i j) h)
    refine ⟨⟨A,B,inv ?_,inv ?_⟩,Units.ext ha.symm⟩
    · rw [ha,hb,← Units.val_mul]; simp [mul_assoc]
    · rw [ha,hb,← Units.val_mul]; simp [mul_assoc]

end MathlibExt.NumberTheory
