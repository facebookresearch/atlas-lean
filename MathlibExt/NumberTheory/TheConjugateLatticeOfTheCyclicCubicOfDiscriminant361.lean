/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # The conjugate lattice in a cyclic cubic power order -/

namespace MetaMathlibExt
open Polynomial IntermediateField
private abbrev f {R : Type*} [Ring R] (r : R) := r^3+2*r^2-5*r+1
private abbrev s {R : Type*} [Ring R] (r : R) := r^2+2*r-4
private abbrev t {R : Type*} [Ring R] (r : R) := -r^2-3*r+2
private lemma irr : Irreducible (f (X:ℚ[X])) := by
  have mon : (f (X:ℤ[X])).Monic := by dsimp [f]; monicity!
  apply (show (f (X:ℤ[X])).map (algebraMap ℤ ℚ)=f X by simp [f]) ▸
    (mon.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
  apply mon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
  simp only [f,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_ofNat,Polynomial.map_one]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (f (X:(ZMod 2)[X])).natDegree=3 by dsimp [f]; compute_degree!]; decide
  · intro x; simp only [IsRoot,eval_add,eval_sub,eval_pow,eval_mul,eval_X,eval_one,eval_ofNat]
    revert x; decide +kernel
private lemma lattice {K : Type*} [Field K] [CharZero K] (r : K) (fr : f r = 0)
    (e : Module.Basis (Fin 3) ℚ K) (E : ⇑e = ![1, r, r ^ 2]) :
    let v : Fin 3 → K := ![r,s r,t r]; let H := AddSubgroup.closure (Set.range v)
    LinearIndependent ℚ v ∧ H≤(Algebra.adjoin ℤ {r}).toSubring.toAddSubgroup ∧
      H.relIndex (Algebra.adjoin ℤ {r}).toSubring.toAddSubgroup=2 := by
  classical
  let v : Fin 3 → K := ![r,s r,t r]; let H := AddSubgroup.closure (Set.range v)
  let S := (Algebra.adjoin ℤ {r}).toSubring.toAddSubgroup
  let M : Matrix (Fin 3) (Fin 3) ℚ := !![0,-4,2;1,2,-3;0,1,-1]
  have coord (i : Fin 3) : e.equivFun (v i)=M.col i := by
    have eq : v i=M 0 i • e 0+M 1 i • e 1+M 2 i • e 2 := by
      rw [E]; fin_cases i <;> norm_num [v,M,s,t,Algebra.smul_def] <;> ring
    rw [eq]; ext j; simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      Module.Basis.equivFun_apply,Module.Basis.repr_self]; fin_cases j <;> simp
  have det : M.det= -2 := by rw [Matrix.det_fin_three]; decide +kernel
  have li : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp e.equivFun.toLinearMap
    rw [show (e.equivFun.toLinearMap ∘ v)=M.col from funext coord]
    apply Matrix.linearIndependent_cols_of_det_ne_zero; rw [det]; norm_num
  let b := basisOfLinearIndependentOfCardEqFinrank li (by rw [Module.finrank_eq_card_basis e])
  have B : ⇑b=v := coe_basisOfLinearIndependentOfCardEqFinrank ..
  have Sg : S=AddSubgroup.closure (Set.range ⇑e) := by
    apply le_antisymm _ ((AddSubgroup.closure_le S).mpr ?_)
    · intro z hz; change z∈Algebra.adjoin ℤ {r} at hz
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz; obtain ⟨q,rfl⟩ := hz
      let F : ℤ[X] := f X
      have mon : F.Monic := by dsimp [F,f]; monicity!
      have deg : F.natDegree=3 := by dsimp [F,f]; compute_degree!
      have root : aeval r F=0 := by simpa [F,f,map_ofNat] using fr
      have d := natDegree_modByMonic_lt q mon (by
        intro V; rw [V,natDegree_one] at deg; contradiction)
      rw [deg] at d; change aeval r q∈_; rw [← aeval_modByMonic_eq_self_of_root (p:=q) root]
      change (q %ₘ F).eval₂ _ r∈_; rw [eval₂_eq_sum_range' _ d]
      apply AddSubgroup.sum_mem; intro i hi; rw [Finset.mem_range] at hi
      have ei : r^i=e ⟨i,hi⟩ := by interval_cases i <;> simp [E]
      rw [ei,eq_intCast,← zsmul_eq_mul]; exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure
        (Set.mem_range_self _)) _
    · rintro _ ⟨i,rfl⟩; change e i∈Algebra.adjoin ℤ {r}; rw [E]; have R : r∈Algebra.adjoin ℤ {r} :=
        Algebra.subset_adjoin (Set.mem_singleton _)
      fin_cases i
      · exact (Algebra.adjoin ℤ {r}).one_mem
      · exact R
      · exact (Algebra.adjoin ℤ {r}).pow_mem R 2
  have le : H≤S := by
    apply (AddSubgroup.closure_le S).mpr; rintro _ ⟨i,rfl⟩; change v i∈Algebra.adjoin ℤ {r}
    have R : r∈Algebra.adjoin ℤ {r} := Algebra.subset_adjoin (Set.mem_singleton _)
    let U := Algebra.adjoin ℤ {r}; fin_cases i
    · exact R
    · exact U.sub_mem (U.add_mem (U.pow_mem R 2) (U.mul_mem (U.natCast_mem 2) R)) (U.natCast_mem 4)
    · exact U.add_mem (U.sub_mem (U.neg_mem (U.pow_mem R 2)) (U.mul_mem (U.natCast_mem 3) R))
        (U.natCast_mem 2)
  have D := AddSubgroup.relIndex_eq_abs_det H S le b e (by rw [B]) Sg
  have mat : e.toMatrix v=M := by ext i j; exact congrFun (coord j) i
  rw [Module.Basis.det_apply,B,mat,det] at D; norm_num at D; exact ⟨li,le,by exact_mod_cast D⟩

/-- **The conjugates of a root of the cyclic cubic of polynomial discriminant 361 span index two.**
Let $r$ be a root of $X^3+2X^2-5X+1$, whose discriminant is $19^2$. Its conjugates are $r$,
$r^2+2r-4$ and $-r^2-3r+2$; they form a normal basis of $\mathbb Q(r)$ over $\mathbb Q$, but their
additive span has index two in $\mathbb Z[r]$.

Source: K. Conrad, [*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
Table 2, p. 3, last row. The cycle, normal basis and lattice index are derived here. -/
public theorem the_conjugate_lattice_of_the_cyclic_cubic_of_discriminant_361
    {K : Type*} [Field K] [CharZero K] (r : K) (h : r ^ 3 + 2 * r ^ 2 - 5 * r + 1 = 0)
    (gen : ℚ⟮r⟯ = ⊤) :
    let v : Fin 3 → K := ![r,r^2+2*r-4,-r^2-3*r+2]
    let H := AddSubgroup.closure (Set.range v)
    let S := (Algebra.adjoin ℤ {r}).toSubring.toAddSubgroup
    (⟨1,2,-5,1⟩ : Cubic ℤ).discr=361 ∧ minpoly ℚ r=X^3+2*X^2-5*X+1 ∧ IsGalois ℚ K ∧
    (∃ σ : K ≃ₐ[ℚ] K, σ r=v 1 ∧ σ (v 1)=v 2 ∧ σ (v 2)=r ∧ orderOf σ=3 ∧ Subgroup.zpowers σ=⊤) ∧
    LinearIndependent ℚ v ∧ H≤S ∧ H.relIndex S=2 := by
  classical
  let P : ℚ[X] := f X; have mon : P.Monic := by dsimp [P,f]; monicity!
  have deg : P.natDegree=3 := by dsimp [P,f]; compute_degree!
  have ev (u : K) : aeval u P=f u := by simp [P,f,map_ofNat]
  have F : aeval r P=0 := (ev r).trans h; have I : IsIntegral ℚ r := ⟨P,mon,F⟩
  have mp : minpoly ℚ r=P := (minpoly.eq_of_irreducible_of_monic irr F mon).symm
  let pb := PowerBasis.ofAdjoinSimpleEqTop I gen
  have G : pb.gen=r := PowerBasis.ofAdjoinSimpleEqTop_gen ..
  have dim : pb.dim=3 := (PowerBasis.ofAdjoinSimpleEqTop_dim ..).trans (mp ▸ deg)
  let _ := pb.finite; let e := pb.basis.reindex (finCongr dim)
  have E : ⇑e = ![1,r,r^2] := by
    funext i; rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,G]; fin_cases i <;> simp
  obtain ⟨li,le,idx⟩ := lattice r h e E
  have st : s (s r)=t r := by dsimp [s,t]; linear_combination (r+2)*h
  have ts : t (s r)=r := by dsimp [s,t]; linear_combination (-r-2)*h
  have fs : f (s r)=0 := by dsimp [f,s]; linear_combination (r^3+4*r^2-r-11)*h
  let g := pb.lift (s r) (by rw [G,mp,ev,fs]); let σ := AlgEquiv.ofBijective g g.bijective
  have sr : σ r=s r := by change g r=_; rw [← G]; exact pb.lift_gen ..
  have ss : σ (s r)=t r := by simp only [s,map_sub,map_add,map_pow,map_mul,map_ofNat,sr] ; exact st
  have tt : σ (t r)=r := by
    simp only [t,map_sub,map_add,map_neg,map_pow,map_mul,map_ofNat,sr]; exact ts
  have ne : σ≠1 := by intro eq; exact li.injective.ne (by decide : (0:Fin 3)≠1) (sr ▸ eq ▸ rfl)
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have order : orderOf σ=3 := orderOf_eq_prime (by
    apply AlgEquiv.ext; intro x; apply AlgHom.congr_fun (pb.algHom_ext (f:=(σ^3).toAlgHom)
      (g:=(1 : K ≃ₐ[ℚ] K).toAlgHom) (by rw [G]; change σ (σ (σ r))=r; rw [sr,ss,tt]))) ne
  have card : Nat.card (K ≃ₐ[ℚ] K)=3 := by
    have low := Nat.le_of_dvd (Nat.card_pos (α:=K ≃ₐ[ℚ] K)) (orderOf_dvd_natCard σ)
    have up := AlgEquiv.card_le (F:=ℚ) (K:=K); rw [← Nat.card_eq_fintype_card,pb.finrank,dim] at up
    omega
  exact ⟨by decide,mp,IsGalois.of_card_aut_eq_finrank _ _ (by rw [card,pb.finrank,dim]),
    ⟨σ,sr,ss,tt,order,zpowers_eq_top_of_prime_card card ne⟩,li,le,idx⟩

end MetaMathlibExt
