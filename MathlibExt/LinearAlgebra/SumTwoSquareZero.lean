/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.SetTheory.Cardinal.Order
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-!
# When is an operator a sum of two operators of square zero?

For a split operator in characteristic different from two, the answer is precisely when it is
similar to its negative. For necessity, the difference of the summands gives the similarity on
the stable range, and alternating signs in the nilpotent Jordan chains handle the stable kernel.
For sufficiency we use the similarity to exchange opposite primary spaces by an involution, then
split the operator using the involution's two projections.
-/

open Module LinearMap Set

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Alternating signs along each Jordan chain give an involution anticommuting with
any nilpotent endomorphism, including in characteristic two. -/
private theorem exists_anticommuting_involution_of_isNilpotent [FiniteDimensional K V]
    (N : Module.End K V) (hN : IsNilpotent N) :
    ∃ Q : V ≃ₗ[K] V, (∀ x, Q (Q x) = x) ∧ ∀ x, Q (N x) = -N (Q x) := by
  classical
  obtain ⟨k, d, b, hzero, hsucc, _⟩ := N.exists_jordanBasis_of_isNilpotent hN
  let J : Module.End K V := b.constr K fun p ↦ (-1 : K) ^ p.2.val • b p
  have hb (p : Σ i, Fin (d i + 1)) : J (b p) = (-1 : K) ^ p.2.val • b p :=
    b.constr_basis ..
  have hJJ : J ∘ₗ J = LinearMap.id := by
    apply b.ext
    intro p
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hb, map_smul, smul_smul, ← mul_pow]
    simp
  have hJ (x : V) : J (J x) = x := DFunLike.congr_fun hJJ x
  have hanti : J ∘ₗ N = -(N ∘ₗ J) := by
    apply b.ext
    rintro ⟨i, j⟩
    change J (N (b ⟨i, j⟩)) = -N (J (b ⟨i, j⟩))
    refine Fin.cases ?_ (fun q ↦ ?_) j
    · simp [hzero, hb]
    · simp [hsucc, hb, pow_succ]
  exact ⟨{ J with invFun := J, left_inv := hJ, right_inv := hJ }, hJ,
    fun x ↦ DFunLike.congr_fun hanti x⟩

/-- If an involution anticommutes with `T`, composing `T` with the two sign projections
splits it into two square-zero endomorphisms. No finite-dimensionality is needed. -/
private theorem squareZero_split_of_anticommuting_involution [NeZero (2 : K)]
    (T J : Module.End K V) (hJ : J ^ 2 = 1) (hanti : J * T = -(T * J)) :
    let A := (2 : K)⁻¹ • (T * (1 + J))
    let B := (2 : K)⁻¹ • (T * (1 - J))
    A + B = T ∧ A ^ 2 = 0 ∧ B ^ 2 = 0 := by
  dsimp only
  have hsq (P R : Module.End K V) (hswap : P * T = T * R) (hkill : R * P = 0) :
      ((2 : K)⁻¹ • (T * P)) ^ 2 = 0 := by
    have h : (T * P) * (T * P) = 0 := calc
      _ = T * ((P * T) * P) := by simp only [mul_assoc]
      _ = 0 := by rw [hswap, mul_assoc T R P, hkill, mul_zero, mul_zero]
    rw [sq, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]
  refine ⟨?_, hsq (1 + J) (1 - J) ?_ ?_, hsq (1 - J) (1 + J) ?_ ?_⟩
  · have h : T * (1 + J) + T * (1 - J) = T + T := by
      rw [mul_add, mul_sub, mul_one]
      abel
    rw [← smul_add, h, ← two_smul K T, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]
  · simp [add_mul, mul_add, hanti, sub_eq_add_neg]
  · simp [sub_mul, mul_add, ← sq, hJ, add_comm]
  · simp [sub_mul, mul_add, hanti]
  · simp [mul_sub, add_mul, ← sq, hJ, add_comm]

/-- **A sum of two square-zero operators is similar to its negative.**
For an endomorphism of a finite-dimensional space over any field, if $T=A+B$ with $A^2=B^2=0$,
there is an invertible linear map $P$ with $PTP^{-1}=-T$. This direction does not require the
characteristic polynomial to split.

Source: C. de Seguins Pazzis, *Sums of two square-zero selfadjoint or skew-selfadjoint
endomorphisms*, Linear Algebra Appl. 693 (2024), 140–213,
[DOI](https://doi.org/10.1016/j.laa.2023.06.020), read in
[arXiv:2210.03955v1](https://arxiv.org/pdf/2210.03955v1), §1.2, Theorem 1.2(i) ⇒ (iv).
The cited implication concerns characteristic different from two; the characteristic-two case
is immediate because negation is the identity. The paper attributes the classical result to
Wang–Wu and Botha. -/
public theorem exists_conj_eq_neg_of_add_squareZero [FiniteDimensional K V]
    (T A B : Module.End K V) (hT : T = A + B) (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) :
    ∃ P : V ≃ₗ[K] V, P.conj T = -T := by
  let D := A - B
  have hAA : A * A = 0 := by simpa only [pow_two] using hA
  have hBB : B * B = 0 := by simpa only [pow_two] using hB
  have hanti : D * T = -(T * D) := by
    simp only [D, hT, sub_mul, add_mul, mul_add, mul_sub, hAA, hBB]
    abel
  have hsq : T ^ 2 = -(D ^ 2) := by
    simp only [D, hT, pow_two, sub_mul, add_mul, mul_add, mul_sub, hAA, hBB]
    abel
  have hcomm : Commute D (T ^ 2) := by
    rw [hsq]
    exact (Commute.self_pow D 2).neg_right
  -- Take an even stabilizing power: it commutes with both T and D.
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (T.eventually_iSup_ker_pow_eq.and T.eventually_iInf_range_pow_eq)
  let k := 2 * n
  obtain ⟨hkU, hkW⟩ := hn k (by dsimp [k]; omega)
  let S := T ^ k
  let U := LinearMap.ker S
  let W := LinearMap.range S
  have hUW : IsCompl U W := by
    simpa only [hkU, hkW] using T.isCompl_iSup_ker_pow_iInf_range_pow
  have hTS : Commute T S := Commute.self_pow T k
  have hDS : Commute D S := by simpa only [S, k, pow_mul] using hcomm.pow_right n
  have hTU : ∀ x ∈ U, T x ∈ U := by
    intro x hx
    change S (T x) = 0
    change S x = 0 at hx
    rw [← mul_apply_eq_comp, ← hTS.eq, mul_apply_eq_comp, hx, map_zero]
  have stableRange (L : Module.End K V) (hLS : Commute L S) : ∀ x ∈ W, L x ∈ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨L x, LinearMap.congr_fun hLS.eq.symm x⟩
  let F := T.restrict hTU
  let G := T.restrict (stableRange T hTS)
  let H := D.restrict (stableRange D hDS)
  have hF : IsNilpotent F := by
    refine ⟨k, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
    change ((T.restrict hTU ^ k) x : V) = 0
    rw [Module.End.pow_restrict k hTU, LinearMap.coe_restrict_apply]
    exact x.property
  obtain ⟨Q, _, hQ⟩ := exists_anticommuting_involution_of_isNilpotent F hF
  have hH : Function.Injective H := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have hxD : D (x : V) = 0 := congrArg Subtype.val hx
    have hxT : (T ^ 2) (x : V) = 0 := by
      rw [hsq, LinearMap.neg_apply, pow_two, mul_apply_eq_comp, hxD, map_zero, neg_zero]
    have hxU : (x : V) ∈ U := by
      change (x : V) ∈ LinearMap.ker (T ^ k)
      rw [← hkU]
      exact Submodule.mem_iSup_of_mem 2 (LinearMap.mem_ker.mpr hxT)
    have hxUW : (x : V) ∈ U ⊓ W := ⟨hxU, x.property⟩
    apply Subtype.ext
    change (x : V) = 0
    simpa only [hUW.inf_eq_bot, Submodule.mem_bot] using hxUW
  let R := LinearEquiv.ofInjectiveEndo H hH
  have hR (w : W) : R (G w) = -G (R w) :=
    Subtype.ext (LinearMap.congr_fun hanti (w : V))
  let e := Submodule.prodEquivOfIsCompl U W hUW
  let P := e.symm.trans ((Q.prodCongr R).trans e)
  have hP (z : U × W) : P (e z) = e (Q z.1, R z.2) := by simp [P]
  have he (u : U) (w : W) : e (F u, G w) = T (e (u, w)) := (map_add T _ _).symm
  have hPT (x : V) : P (T x) = -T (P x) := by
    obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
    rw [← he, hP, hP, ← he, hQ, hR]
    exact map_neg e (F (Q u), G (R w))
  refine ⟨P, LinearMap.ext fun x ↦ ?_⟩
  rw [LinearEquiv.conj_apply_apply, hPT, P.apply_symm_apply, LinearMap.neg_apply]

variable [FiniteDimensional K V]

private theorem iSup_maxGenEigenspace_eq_top_of_split_charpoly
    (T : Module.End K V) (hsplit : T.charpoly.Splits) :
    (⨆ x : K, T.maxGenEigenspace x) = ⊤ := by
  obtain ⟨_, _, μ, b, hzero, hsucc, _⟩ := T.exists_jordanBasis_of_charpoly_splits hsplit
  apply (Submodule.eq_top_iff_forall_basis_mem b).2
  rintro ⟨i, j⟩
  apply (le_iSup T.maxGenEigenspace (μ i))
  rw [T.mem_maxGenEigenspace]
  induction j using Fin.induction with
  | zero => exact ⟨1, by simp [hzero]⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [pow_succ, hsucc, hn]⟩

private theorem exists_extension_maxGenEigenspace
    (T : Module.End K V) (hsplit : T.charpoly.Splits)
    (g : ∀ x : K, T.maxGenEigenspace x →ₗ[K] V) :
    ∃ J : V →ₗ[K] V, ∀ (x : K) (v : T.maxGenEigenspace x), J v.val = g x v := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace (iSup_maxGenEigenspace_eq_top_of_split_charpoly T hsplit)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap T.maxGenEigenspace) h
  refine ⟨(DirectSum.toModule K K V g).comp e.symm.toLinearMap, ?_⟩
  intro x v
  have hv : e.symm v.val = DirectSum.lof K K (fun y ↦ T.maxGenEigenspace y) x v :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_lof T.maxGenEigenspace x v).symm
  exact (congrArg (DirectSum.toModule K K V g) hv).trans (DirectSum.toModule_lof ..)

private theorem ext_on_maxGenEigenspace
    (T : Module.End K V) (hsplit : T.charpoly.Splits) {J J' : V →ₗ[K] V}
    (h : ∀ (x : K) (v : T.maxGenEigenspace x), J v.val = J' v.val) : J = J' := by
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff,
    ← iSup_maxGenEigenspace_eq_top_of_split_charpoly T hsplit]
  exact iSup_le fun x v hv ↦ h x ⟨v, hv⟩

omit [FiniteDimensional K V] in
private theorem anti_mapsTo_primary (T C : End K V) (h : ∀ v, C (T v) = -T (C v)) (a : K) :
    MapsTo C (T.maxGenEigenspace a) (T.maxGenEigenspace (-a)) := by
  have he : T.comp C = C.comp (-T) := LinearMap.ext fun x => by simp [h]
  intro x hx
  apply mapsTo_genEigenspace_of_comp C he (-a) ⊤
  obtain ⟨k, hk⟩ := (T.mem_maxGenEigenspace a x).mp hx
  apply ((-T).mem_maxGenEigenspace (-a) x).mpr
  refine ⟨k, ?_⟩
  have hs : (-T - (-a) • 1 : End K V) = (-1 : K) • (T - a • 1) := by
    simp [sub_eq_add_neg]
  rw [hs, smul_pow, LinearMap.smul_apply, hk, smul_zero]

private theorem involution_of_similar_neg [NeZero (2 : K)] (T : End K V)
    (hsplit : T.charpoly.Splits)
    (P : V ≃ₗ[K] V) (hP : P.conj T = -T) :
    ∃ J : End K V, J ^ 2 = 1 ∧ J * T = -(T * J) := by
  classical
  let E := T.maxGenEigenspace
  have hT (a : K) : MapsTo T (E a) (E a) := mapsTo_maxGenEigenspace_of_comm (Commute.refl T) a
  let N := T.restrict (hT 0)
  have hN : IsNilpotent N := by
    simpa [N] using T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap 0
  obtain ⟨Q, hQ, hQN⟩ := exists_anticommuting_involution_of_isNilpotent N hN
  have p (x : V) : P (T x) = -T (P x) := by
    simpa using congrArg (fun f : End K V => f (P x)) hP
  have q (x : V) : P.symm (T x) = -T (P.symm x) := by
    apply P.injective; simp [p]
  -- This arbitrary order only chooses which side of a nonzero opposite pair uses P.
  let _ : LinearOrder K := linearOrderOfSTO WellOrderingRel
  let g (a : K) : E a →ₗ[K] V := if h : a = 0 then by
      subst a; exact (E 0).subtype.comp Q.toLinearMap
    else if a < -a then P.toLinearMap.comp (E a).subtype else P.symm.toLinearMap.comp (E a).subtype
  obtain ⟨J, hJ⟩ := exists_extension_maxGenEigenspace T hsplit g
  have hzero (x : E 0) : J x.val = (Q x).val := by simpa [g] using hJ 0 x
  have hlt {a : K} (ha : a ≠ 0) (hs : a < -a) (x : V) (hx : x ∈ E a) : J x = P x := by
    simpa [g, ha, hs] using hJ a ⟨x, hx⟩
  have hgt {a : K} (ha : a ≠ 0) (hs : ¬ a < -a) (x : V) (hx : x ∈ E a) : J x = P.symm x := by
    simpa [g, ha, hs] using hJ a ⟨x, hx⟩
  refine ⟨J, ext_on_maxGenEigenspace T hsplit ?_, ext_on_maxGenEigenspace T hsplit ?_⟩
  · intro a x
    change J (J x.val) = x.val
    by_cases h : a = 0
    · subst a; rw [hzero x, hzero, hQ]
    have ne : a ≠ -a := by
      intro he
      have h2 : (2 : K) * a = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
      exact h ((mul_eq_zero.mp h2).resolve_left (NeZero.ne _))
    by_cases hl : a < -a
    · rw [hlt h hl _ x.property]
      exact (hgt (neg_ne_zero.mpr h) (by simpa using hl.not_gt) (P x.val)
        (anti_mapsTo_primary T P.toLinearMap p a x.property)).trans (P.symm_apply_apply _)
    · have hl' : -a < a := lt_of_le_of_ne (le_of_not_gt hl) ne.symm
      rw [hgt h hl _ x.property]
      exact (hlt (neg_ne_zero.mpr h) (by simpa using hl') (P.symm x.val)
        (anti_mapsTo_primary T P.symm.toLinearMap q a x.property)).trans (P.apply_symm_apply _)
  · intro a x
    change J (T x.val) = -T (J x.val)
    by_cases h : a = 0
    · subst a
      change J (N x).val = -T (J x.val)
      rw [hzero (N x), hzero x]; exact congrArg Subtype.val (hQN x)
    by_cases hl : a < -a
    · rw [hlt h hl _ (hT a x.property), hlt h hl _ x.property, p]
    · rw [hgt h hl _ (hT a x.property), hgt h hl _ x.property, q]

/-- **A square-zero sum criterion for split operators in characteristic other than two.**
Let $T$ act on a finite-dimensional space over a field of characteristic different from two.
Assume its characteristic polynomial splits over the field. Then $T=A+B$ with $A^2=B^2=0$ if
and only if $PTP^{-1}=-T$ for some invertible linear map $P$ over the same field. Neither $T$
nor its summands need be invertible.

Source: C. de Seguins Pazzis, *Sums of two square-zero selfadjoint or skew-selfadjoint
endomorphisms*, Linear Algebra Appl. 693 (2024), 140–213,
[DOI](https://doi.org/10.1016/j.laa.2023.06.020), read in
[arXiv:2210.03955v1](https://arxiv.org/pdf/2210.03955v1), Notation 1.1 and §1.2,
Theorem 1.2(i) ⇔ (iv). The paper attributes the classical result to Wang–Wu and Botha. The split
case is derived here using opposite primary spaces and nilpotent Jordan chains.

Source claims: Theorem 1.2(i) ⇔ (iv) of arXiv:2210.03955v1 (§1.2) states this equivalence for
every endomorphism of a finite-dimensional space over a field of characteristic other than two,
without any assumption that the characteristic polynomial splits. -/
public theorem exists_add_squareZero_iff_similar_neg [NeZero (2 : K)] (T : End K V)
    (hsplit : T.charpoly.Splits) :
    (∃ A B : End K V, A ^ 2 = 0 ∧ B ^ 2 = 0 ∧ T = A + B) ↔
      ∃ P : V ≃ₗ[K] V, P.conj T = -T := by
  constructor
  · rintro ⟨A, B, hA, hB, hT⟩
    exact exists_conj_eq_neg_of_add_squareZero T A B hT hA hB
  · rintro ⟨P, hP⟩
    obtain ⟨J, hJ, hanti⟩ := involution_of_similar_neg T hsplit P hP
    obtain ⟨hsum, hA, hB⟩ := squareZero_split_of_anticommuting_involution T J hJ hanti
    exact ⟨_, _, hA, hB, hsum.symm⟩

end Module.End
