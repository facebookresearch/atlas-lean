/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # A reducible quartic with independent quadratic swaps -/

namespace MetaMathlibExt
open Polynomial IntermediateField
private lemma quad {F : Type*} [Field F] [CharZero F] (m : ℕ) (ns : ∀ x : F, x^2≠ -(m:F)) :
    Irreducible (X^2+C (m:F)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have D : (X^2+C (m:F)).natDegree=2 := by compute_degree!
    rw [D]; decide
  · intro x; simp only [IsRoot,eval_add,eval_pow,eval_X,eval_C]; intro E
    exact ns x (by linear_combination E)
private lemma degree {K : Type*} [Field K] [CharZero K] (a b : K)
    (A : a ^ 2 = -7) (B : b ^ 2 = -11) (gen : ℚ⟮a, b⟯ = ⊤) : Module.finrank ℚ K=4 := by
  let F := ℚ⟮a⟯; let x := AdjoinSimple.gen ℚ a
  let P : ℚ[X] := X^2+C 7
  have H : aeval a P=0 := by simp [P,A,map_ofNat]
  have M : minpoly ℚ a=P := (minpoly.eq_of_irreducible_of_monic
    (quad 7 (by intro s E; norm_num at E; nlinarith [sq_nonneg s])) H
    (by dsimp [P]; monicity!)).symm
  have I : IsIntegral ℚ a := ⟨P,by dsimp [P]; monicity!,H⟩
  let pb := adjoin.powerBasis I; have D : pb.dim=2 := by
    rw [adjoin.powerBasis_dim,M]; dsimp [P]; compute_degree!
  let e := pb.basis.reindex (finCongr D)
  have E : ⇑e = ![(1:F),x] := by
    funext i; rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,adjoin.powerBasis_gen]
    change x^i.val=_; fin_cases i <;> simp
  have unique (m n : ℚ) (h : (m:K)+n*a=0) : m=0 ∧ n=0 := by
    have X : m • e 0+n • e 1=0 := by apply Subtype.ext; simpa [E,x,Algebra.smul_def] using h
    have T := congrArg e.equivFun X; simp only [map_add,map_smul,map_zero] at T
    constructor <;> [have U := congrFun T 0; have U := congrFun T 1] <;>
      simpa [Module.Basis.equivFun_apply,Module.Basis.repr_self] using U
  have N : ∀ y : F, y^2≠ -11 := by
    intro y Y; let m := e.repr y 0; let n := e.repr y 1
    have rep : (y:K)=(m:K)+n*a := by
      have T := congrArg (fun u : F ↦ (u:K)) (e.sum_repr y).symm
      simpa [Fin.sum_univ_two,E,x,m,n,Algebra.smul_def] using T
    have YY : (y:K)^2= -11 := congrArg Subtype.val Y
    rw [rep] at YY
    obtain ⟨h0,h1⟩ := unique (m^2-7*n^2+11) (2*m*n) (by push_cast; linear_combination YY-n^2*A)
    rcases mul_eq_zero.mp h1 with H|H
    · have m0 : m=0 := by
        rcases mul_eq_zero.mp H with h|h
        · norm_num at h
        · exact h
      rw [m0] at h0
      exact (by norm_num : ¬IsSquare (77:ℚ)) ⟨7*n,by nlinarith⟩
    · rw [H] at h0; nlinarith [sq_nonneg m]
  let Q : F[X] := X^2+C 11
  have V : aeval b Q=0 := by simp [Q,B,map_ofNat]
  have M' := minpoly.eq_of_irreducible_of_monic (quad 11 N) V (show Q.Monic by dsimp [Q]; monicity!)
  have I' : IsIntegral F b := ⟨Q,by dsimp [Q]; monicity!,V⟩
  have T : (↥F)⟮b⟯=⊤ := by apply restrictScalars_injective ℚ; rw [restrictScalars_top]; exact
      (adjoin_simple_adjoin_simple ℚ a b).trans gen
  let pb' := PowerBasis.ofAdjoinSimpleEqTop I' T; let _ := pb'.finite
  rw [← Module.finrank_mul_finrank ℚ F K,adjoin.finrank I,M,pb'.finrank,
    PowerBasis.ofAdjoinSimpleEqTop_dim,M'.symm]
  have d : P.natDegree=2 := by dsimp [P]; compute_degree!
  have d' : Q.natDegree=2 := by dsimp [Q]; compute_degree!
  change P.natDegree*Q.natDegree=4; rw [d,d']
private abbrev f {R : Type*} [Ring R] (x : R) := x^4+3*x+20
private abbrev roots {K : Type*} [Field K] (a b : K) : Fin 4 → K :=
  ![(-3+a)/2,(-3-a)/2,(3+b)/2,(3-b)/2]

set_option maxHeartbeats 3000000 in
-- Enumerate the 49 entries of the discriminant matrix, then evaluate its determinant.
private lemma disc : (f (X:ℚ[X])).discr=77*163^2 := by
  let P := f (X:ℚ[X]); have deg : P.natDegree=4 := by dsimp [P,f]; compute_degree!
  let e : Fin (P.natDegree-1+P.natDegree) ≃ Fin 7 := finCongr (by omega)
  let M : Matrix (Fin 7) (Fin 7) ℚ := !![20,0,0,3,0,0,0;
      3,20,0,0,3,0,0;
      0,3,20,0,0,3,0;
      0,0,3,4,0,0,3;
      1,0,0,0,4,0,0;
      0,1,0,0,0,4,0;
      0,0,1,0,0,0,4]
  have mat : P.sylvesterDeriv.reindex e e=M := by
    ext ⟨i,hi⟩ ⟨j,hj⟩
    simp only [e,Matrix.reindex_apply,Matrix.submatrix_apply,finCongr_symm,finCongr_apply,
      Fin.cast_mk,sylvesterDeriv,deg,Nat.reduceSub,OfNat.ofNat_ne_zero,↓reduceDIte,
      sylvester,Matrix.updateRow_apply,Matrix.of_apply,Fin.addCases,Fin.val_castLT,Fin.val_subNat,
      Fin.val_cast,Set.mem_Icc,Fin.mk.injEq,coeff_derivative]
    interval_cases i <;> interval_cases j <;> norm_num [P,f,M,coeff_add,← C_ofNat,coeff_C_mul_X,
      coeff_X_pow,coeff_C,coeff_X]
  rw [Polynomial.discr,← Matrix.det_reindex_self e,mat,deg]; norm_num
  let L : Matrix (Fin 7) (Fin 7) ℚ := !![1,0,0,0,0,0,0;
      3/20,1,0,0,0,0,0;
      0,3/20,1,0,0,0,0;
      0,0,3/20,1,0,0,0;
      1/20,0,0,-1200/31919,1,0,0;
      0,1/20,0,180/31919,-4800/127757,1,0;
      0,0,1/20,-27/31919,720/127757,-19200/511271,1]
  let U : Matrix (Fin 7) (Fin 7) ℚ := !![20,0,0,3,0,0,0;
      0,20,0,-9/20,3,0,0;
      0,0,20,27/400,-9/20,3,0;
      0,0,0,31919/8000,27/400,-9/20,3;
      0,0,0,0,127757/31919,-540/31919,3600/31919;
      0,0,0,0,0,511271/127757,-1620/127757;
      0,0,0,0,0,0,2045813/511271]
  have prod : L*U=M := by decide +kernel
  have lower : L.IsLowerTriangular := by
    have H : ∀ i j : Fin 7, (decide (i < j) && decide (L i j ≠ 0)) = false := by decide +kernel
    intro i j h; have T := H i j; simpa [show i < j from h] using T
  have upper : U.IsUpperTriangular := by
    have H : ∀ i j : Fin 7, (decide (j < i) && decide (U i j ≠ 0)) = false := by decide +kernel
    intro i j h; have T := H i j; simpa [show j < i from h] using T
  rw [← prod,Matrix.det_mul,Matrix.det_of_isLowerTriangular L lower,
    Matrix.det_of_isUpperTriangular upper]
  decide +kernel

/-- **The reducible quartic $X^4+3X+20$ has two root orbits.**
It factors as $(X^2+3X+4)(X^2-3X+5)$, so its splitting field is obtained by adjoining square roots
of $-7$ and $-11$. Its Klein four group changes the signs independently, exchanging roots only
within the two quadratic factors.

Source: K. Conrad, [*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
Remark 4.4, p. 13. The independently labeled root actions are derived here. -/
public theorem two_quadratic_root_orbits_for_the_reducible_quartic_x_four_plus_three_x_plus_twenty
    {K : Type*} [Field K] [CharZero K] (a b : K) (A : a ^ 2 = -7) (B : b ^ 2 = -11)
    (gen : ℚ⟮a, b⟯ = ⊤) :
    let P : ℚ[X] := X^4+3*X+20; let V : Fin 4 → K := ![(-3+a)/2,(-3-a)/2,(3+b)/2,(3-b)/2]
    P=(X^2+3*X+4)*(X^2-3*X+5) ∧ (X^3-80*X-9:ℚ[X])=(X-9)*(X^2+9*X+1) ∧
    P.discr=77*163^2 ∧ IsSplittingField ℚ K P ∧ Module.finrank ℚ K=4 ∧
    IsKleinFour (K ≃ₐ[ℚ] K) ∧ P.rootSet K=Set.range V ∧
    ∀ i j : Bool, ∃! σ : K ≃ₐ[ℚ] K, σ a=(if i then -a else a) ∧ σ b=(if j then -b else b) := by
  classical
  let P := f (X:ℚ[X]); let V := roots a b
  have rank := degree a b A B gen
  let _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have fac : P=(X^2+3*X+4)*(X^2-3*X+5) := by dsimp [P,f]; ring
  have P0 : P≠0 := (show P.Monic by dsimp [P,f]; monicity!).ne_zero
  let q := (-3+a)/2; let q' := (-3-a)/2; let c := (3+b)/2; let c' := (3-b)/2
  have xy (r s : K) : (X-C r)*(X-C s)=X^2-C (r+s)*X+C (r*s) := by simp only [map_add,map_mul]; ring
  have prod : P.map (algebraMap ℚ K)=∏ i, (X-C (V i)) := by
    rw [Fin.prod_univ_four,fac,Polynomial.map_mul]; change _=(X-C q)*(X-C q')*(X-C c)*(X-C c')
    rw [mul_assoc ((X-C q)*(X-C q')),xy,xy,show q+q'= -3 by dsimp [q,q']; ring,
      show q*q'=4 by dsimp [q,q']; linear_combination -A/4,
      show c+c'=3 by dsimp [c,c']; ring,show c*c'=5 by dsimp [c,c']; linear_combination -B/4]
    simp [map_ofNat]
  have rr : P.rootSet K=Set.range V := by
    ext x; rw [mem_rootSet_of_ne P0]; rw [← eval_map_algebraMap,prod,eval_prod]
    simp only [Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,eval_sub,eval_X,eval_C,sub_eq_zero,
      Set.mem_range]; exact exists_congr (fun i ↦ eq_comm)
  have SP : IsSplittingField ℚ K P := by
    constructor
    · rw [prod]; exact Splits.prod fun i _ ↦ Splits.X_sub_C _
    · let S := Algebra.adjoin ℚ (P.rootSet K)
      have mem (i : Fin 4) : V i∈S := Algebra.subset_adjoin (rr ▸ Set.mem_range_self i)
      have aS : a∈S := by
        have H := S.sub_mem (mem 0) (mem 1); change q-q'∈S at H
        rw [show q-q'=a by dsimp [q,q']; ring] at H; exact H
      have bS : b∈S := by
        have H := S.sub_mem (mem 2) (mem 3); change c-c'∈S at H
        rw [show c-c'=b by dsimp [c,c']; ring] at H; exact H
      have top : Algebra.adjoin ℚ {a,b}=⊤ := by rw [← adjoin_toSubalgebra_of_isAlgebraic
          (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x),gen,top_toSubalgebra]
      apply top_unique; rw [← top]; apply Algebra.adjoin_le
      rintro _ (rfl|h)
      · exact aS
      · exact Set.mem_singleton_iff.mp h ▸ bS
  let _ := SP
  let _ := Normal.of_isSplittingField (E:=K) P
  let _ : IsGalois ℚ K := ⟨⟩
  have four : Nat.card (K ≃ₐ[ℚ] K)=4 := (IsGalois.card_aut_eq_finrank ℚ K).trans rank
  have pm (σ : K ≃ₐ[ℚ] K) (u : K) (n : ℕ) (H : u^2= -(n:K)) : σ u=u ∨ σ u= -u :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow,H,map_neg,map_natCast])
  let S (σ : K ≃ₐ[ℚ] K) : Bool × Bool := (decide (σ a≠a),decide (σ b≠b))
  have ab (σ : K ≃ₐ[ℚ] K) : σ a=(if (S σ).1 then -a else a) ∧ σ b=(if (S σ).2 then -b else b) := by
    rcases pm σ a 7 A with h|h <;> rcases pm σ b 11 B with j|j <;> simp_all [S]
  have ext {σ τ : K ≃ₐ[ℚ] K} (h : σ a=τ a) (j : σ b=τ b) : σ=τ := by
    have top : Algebra.adjoin ℚ {a,b}=⊤ := by
      rw [← adjoin_toSubalgebra_of_isAlgebraic (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z),
        gen,top_toSubalgebra]
    apply AlgEquiv.ext; exact fun x ↦ AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top top
      (φ₁:=σ.toAlgHom) (φ₂:=τ.toAlgHom) (by
        rintro z (rfl|H)
        · exact h
        · exact Set.mem_singleton_iff.mp H ▸ j)) x
  have inj : Function.Injective S := by
    intro σ τ H; apply ext <;> simp only [(ab σ).1,(ab σ).2,H] <;>
    first | exact (ab τ).1.symm | exact (ab τ).2.symm
  have sur := ((Fintype.bijective_iff_injective_and_card S).mpr ⟨inj,by
    rw [← Nat.card_eq_fintype_card,four]; decide⟩).surjective
  have exponent : Monoid.exponent (K ≃ₐ[ℚ] K)=2 := by
    have dvd := Monoid.exponent_dvd_of_forall_pow_eq_one (G:=K ≃ₐ[ℚ] K) (n:=2) (by
      intro σ; apply ext
      · change σ (σ a)=a; rcases pm σ a 7 A with H|H
        · rw [H,H]
        · rw [H,map_neg,H,neg_neg]
      · change σ (σ b)=b; rcases pm σ b 11 B with H|H
        · rw [H,H]
        · rw [H,map_neg,H,neg_neg])
    have non : Monoid.exponent (K ≃ₐ[ℚ] K)≠1 := by
      obtain ⟨σ,H⟩ := sur (true,false); intro W; have J := Monoid.pow_exponent_eq_one σ
      rw [W,pow_one] at J; simp [J,S] at H
    rcases (Nat.dvd_prime Nat.prime_two).mp dvd with h|h
    · contradiction
    · exact h
  refine ⟨fac,by ring,?_,SP,rank,⟨four,exponent⟩,rr,?_⟩
  · exact disc
  · intro i j; obtain ⟨σ,H⟩ := sur (i,j); have V := ab σ; rw [H] at V
    refine ⟨σ,V,?_⟩; intro τ T; exact ext (T.1.trans V.1.symm) (T.2.trans V.2.symm)

end MetaMathlibExt
