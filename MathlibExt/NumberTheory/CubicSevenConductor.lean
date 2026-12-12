/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Ideal.Basis
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# A nonprincipal conductor in the cube-root-of-seven ring

Reduction modulo the conductor gives the dual numbers over the three-element field. The
smaller order consists precisely of elements reducing to scalars. A putative generator of
the conductor would have norm of absolute value nine, impossible upon reduction modulo seven.

## References

* K. Conrad, *The conductor ideal of an order*, Example 2.4, p. 3,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial AdjoinRoot Matrix Module

private instance cscInst1 : Fact (Nat.Prime 13) := ⟨by decide⟩
private noncomputable abbrev f : ℤ[X] := X ^ 3 - 7
private abbrev S := AdjoinRoot f
private noncomputable abbrev θ : S := root f
private noncomputable abbrev t : S := θ-1
private noncomputable abbrev P := Ideal.span {(3 : S),t}
private abbrev F := ZMod 3
private abbrev D := DualNumber F
private noncomputable abbrev eps : D := DualNumber.eps
private lemma mon : f.Monic := by dsimp [f]; monicity!
private lemma deg : f.natDegree = 3 := by dsimp [f]; compute_degree!
private lemma irred : Irreducible f := by
  have h : Irreducible (X^3-7 : (ZMod 13)[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (X^3-7 : (ZMod 13)[X]).natDegree = 3 := by compute_degree!
      simp [hd]
    · intro z; simp only [IsRoot,eval_sub,eval_X_pow,eval_ofNat]
      exact (by decide +kernel : ∀ z : ZMod 13, z^3-7 ≠ 0) z
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 13)) _ mon
  simpa [f] using h
private noncomputable instance cscInst2 : IsDomain S := AdjoinRoot.isDomain_of_prime irred.prime
private lemma cube : θ^3 = 7 := by
  have h := AdjoinRoot.eval₂_root f
  simpa [f,eval₂_sub,eval₂_pow,eval₂_X,eval₂_ofNat,sub_eq_zero] using h

private noncomputable def basis : Basis (Fin 3) ℤ S :=
  (AdjoinRoot.powerBasis' mon).basis.reindex (finCongr deg)
private lemma basis_eq (i : Fin 3) : basis i = θ^i.val := by
  simp [basis]; rfl
private noncomputable def v (a b c : ℤ) : S := basis.equivFun.symm ![a,b,c]
private lemma v_eq (a b c : ℤ) : v a b c = a + b*θ + c*θ^2 := by
  simp [v,Basis.equivFun_symm_apply,Fin.sum_univ_succ,basis_eq,zsmul_eq_mul,add_assoc]
private lemma repr (x : S) : ∃ a b c, x = v a b c := by
  refine ⟨basis.repr x 0,basis.repr x 1,basis.repr x 2,?_⟩
  apply basis.equivFun.injective; rw [v,basis.equivFun.apply_symm_apply]; funext i
  fin_cases i <;> rfl
private lemma repr_t (x : S) : ∃ a b c : ℤ, x = a+b*t+c*t^2 := by
  obtain ⟨a,b,c,rfl⟩ := repr x; refine ⟨a+b+c,b+2*c,c,?_⟩; rw [v_eq]; dsimp [t]; push_cast; ring

private noncomputable def red : S →+* D :=
  AdjoinRoot.lift (Int.castRingHom D) (1+eps) (by
    simp only [f,eval₂_sub,eval₂_pow,eval₂_X,eval₂_ofNat]
    apply TrivSqZeroExt.ext <;> decide +kernel)
private lemma red_t : red t = eps := by
  rw [show t = root f-1 from rfl,map_sub]; simp [red,AdjoinRoot.lift_root]
private lemma red_surj : Function.Surjective red := by
  intro u; refine ⟨(u.fst.val : S)+(u.snd.val : S)*t,?_⟩
  rw [map_add,map_mul,map_natCast,map_natCast,red_t]; ext <;>
    simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_natCast,
      TrivSqZeroExt.snd_natCast,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,DualNumber.fst_eps,
      DualNumber.snd_eps,ZMod.natCast_zmod_val,mul_zero,zero_add,add_zero,mul_one]
private noncomputable def residue := (TrivSqZeroExt.fstHom F F F).toRingHom.comp red
private lemma residue_t : residue t = 0 := by change (red t).fst = 0; rw [red_t]; rfl
private lemma prime_ideal : P.IsPrime := by
  have he : P = RingHom.ker residue := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro z (rfl | rfl)
      · change residue 3 = 0; rw [map_ofNat]; decide
      · exact residue_t
    · intro x hx; obtain ⟨a,b,c,rfl⟩ := repr_t x
      change residue _ = 0 at hx
      simp only [map_add,map_mul,map_pow,map_intCast,residue_t,mul_zero,zero_pow,
        ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at hx
      obtain ⟨m,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hx
      have h3 : (3:S) ∈ P := Ideal.subset_span (by simp)
      have ht : t ∈ P := Ideal.subset_span (by simp)
      push_cast
      exact P.add_mem (P.add_mem (P.mul_mem_right _ h3) (P.mul_mem_left _ ht))
        (P.mul_mem_left _ (by rw [sq]; exact P.mul_mem_left _ ht))
  exact he ▸ RingHom.ker_isPrime residue

private lemma red_ker : RingHom.ker red = P^2 := by
  have ht : t ∈ P := Ideal.subset_span (by simp)
  have h3 : (3:S) ∈ P := Ideal.subset_span (by simp)
  have ht2 := Ideal.pow_mem_pow ht 2
  have h3t : (3:S)*t ∈ P^2 := by rw [sq]; exact Ideal.mul_mem_mul h3 ht
  have h6 : (6:S) ∈ P^2 := by
    have he : (6:S) = t*t^2+3*t^2+3*t := by dsimp [t]; linear_combination -cube
    rw [he]; exact (P^2).add_mem ((P^2).add_mem ((P^2).mul_mem_left _ ht2)
      ((P^2).mul_mem_left _ ht2)) h3t
  have h3' : (3:S) ∈ P^2 := by
    have h := (P^2).sub_mem (Ideal.pow_mem_pow h3 2) h6; norm_num at h; exact h
  apply le_antisymm
  · intro x hx; obtain ⟨a,b,c,rfl⟩ := repr_t x
    change red _ = 0 at hx
    rw [map_add,map_add,map_mul,map_mul,map_pow,red_t,DualNumber.eps_pow_two,mul_zero,add_zero,
      map_intCast,map_intCast] at hx
    have hA : (a : F) = 0 := by simpa [eps] using congrArg TrivSqZeroExt.fst hx
    have hB : (b : F) = 0 := by simpa [eps] using congrArg TrivSqZeroExt.snd hx
    obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hA
    obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hB
    subst a b; push_cast
    apply (P^2).add_mem _ ((P^2).mul_mem_left _ ht2)
    exact (P^2).add_mem ((P^2).mul_mem_right _ h3')
      ((P^2).mul_mem_right _ ((P^2).mul_mem_right _ h3'))
  · rw [sq,Ideal.mul_le]; intro x hx y hy
    have imag {x : S} (h : x ∈ P) : (red x).fst = 0 := by
      have H : P ≤ RingHom.ker residue := by
        rw [Ideal.span_le]; rintro z (rfl|rfl)
        · change residue 3 = 0; rw [map_ofNat]; decide
        · exact residue_t
      exact H h
    change red (x*y) = 0; rw [map_mul]; ext <;> simp [imag hx,imag hy]

private lemma index_nine : (P^2).toAddSubgroup.index = 9 := by
  rw [← red_ker]; change red.toAddMonoidHom.ker.index = 9
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr
    (show Function.Surjective red.toAddMonoidHom from red_surj)]
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  change Nat.card (F × F) = 9; simp [F]

private lemma det_mult (a b c : ℤ) :
    basis.det (fun i ↦ v a b c * basis i) = a^3+7*b^3+49*c^3-21*a*b*c := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![a,7*c,7*b;b,a,7*c;c,b,a]
  have he (j : Fin 3) : v a b c * basis j = basis.equivFun.symm (fun i ↦ M i j) := by
    rw [Basis.equivFun_symm_apply,basis_eq,v_eq]; simp only [Fin.sum_univ_succ,basis_eq]
    fin_cases j <;> simp [M,zsmul_eq_mul]
    · ring
    · linear_combination (c:S)*cube
    · linear_combination ((c:S)*θ+b)*cube
  rw [Basis.det_apply]
  have hmat : basis.toMatrix (fun j ↦ v a b c * basis j) = M := by
    ext i j; change basis.equivFun (v a b c * basis j) i = _
    rw [he,basis.equivFun.apply_symm_apply]
  rw [hmat]; simp [M,Matrix.det_fin_three]; ring

private lemma not_principal : ¬ (P^2).IsPrincipal := by
  rintro ⟨x,hx⟩
  have hi := index_nine; rw [hx] at hi
  change (Ideal.span {x}).toAddSubgroup.index = 9 at hi
  have hx0 : x ≠ 0 := by
    intro h; rw [h,Ideal.span_singleton_zero] at hi
    have := mon.free_adjoinRoot; have := mon.finite_adjoinRoot
    have : Infinite S := Module.Free.infinite ℤ S
    change (⊥ : AddSubgroup S).index = 9 at hi
    rw [AddSubgroup.index_bot,Nat.card_eq_zero_of_infinite] at hi; contradiction
  obtain ⟨a,b,c,rfl⟩ := repr x
  have h := AddSubgroup.index_eq_natAbs_det basis (Ideal.span {v a b c}).toAddSubgroup
    (Ideal.basisSpanSingleton basis hx0)
  have hh : (fun i ↦ ((Ideal.basisSpanSingleton basis hx0 i).val : S)) =
      (fun i ↦ v a b c * basis i) := funext (Ideal.basisSpanSingleton_apply basis hx0)
  change _ = (basis.det (fun i ↦ ((Ideal.basisSpanSingleton basis hx0 i).val : S))).natAbs at h
  rw [hh] at h
  rw [det_mult,hi] at h
  have hv : a^3+7*b^3+49*c^3-21*a*b*c = 9 ∨ a^3+7*b^3+49*c^3-21*a*b*c = -9 := by omega
  rcases hv with H | H <;> apply_fun (fun x : ℤ ↦ (x : ZMod 7)) at H <;> push_cast at H <;>
    have bad : ∀ u : ZMod 7, u^3 ≠ 9 ∧ u^3 ≠ -9 := by decide +kernel
  all_goals specialize bad a; grind only

/-- **A nonprincipal conductor at the cube root of seven.**
Let $S=\mathbb Z[\theta]$ with $\theta^3=7$, let $P=(3,\theta-1)$ in $S$, and put
$O=\mathbb Z+P^2$. The conductor of $O$ in $S$, consisting of $x$ such that $xS\subseteq O$,
is $P^2$. Here $P$ is prime; $P^2$ has additive index nine and is not principal in $S$.

Source: K. Conrad, *The conductor ideal of an order*, Example 2.4, p. 3,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf>. -/
public theorem cubic_seven_conductor :
    let F := (X ^ 3 - 7 : ℤ[X]); let s := AdjoinRoot.root F
    let Q := Ideal.span {(3 : AdjoinRoot F),s-1}
    Q.IsPrime ∧ (∀ x, (∀ y, ∃ a : ℤ, x*y-(a : AdjoinRoot F) ∈ Q^2) ↔ x ∈ Q^2) ∧
      (Q^2).toAddSubgroup.index = 9 ∧ ¬(Q^2).IsPrincipal := by
  refine ⟨prime_ideal,?_,index_nine,not_principal⟩; intro x; constructor
  · intro H; obtain ⟨a,ha⟩ := H 1; obtain ⟨b,hb⟩ := H t
    change x*1-(a:S) ∈ P^2 at ha; change x*t-(b:S) ∈ P^2 at hb; rw [← red_ker] at ha hb ⊢
    change red _ = 0 at ha hb ⊢
    rw [mul_one,map_sub,map_intCast,sub_eq_zero] at ha
    rw [map_sub,map_mul,red_t,ha,map_intCast,sub_eq_zero] at hb
    have hz : (a : ZMod 3) = 0 := by simpa [eps] using congrArg TrivSqZeroExt.snd hb
    rw [ha]; ext <;> simp [hz]
  · intro h y; refine ⟨0,?_⟩; simpa using (P^2).mul_mem_right y h

end MathlibExt.NumberTheory
