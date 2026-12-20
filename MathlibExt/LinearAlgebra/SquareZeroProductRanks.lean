/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Order.ModularLattice

/-!
# Products of two square-zero maps with prescribed ranks

For a fixed endomorphism, the admissible ordered pairs of factor ranks form a square of
integers, or the set is empty. Restricting the left factor to the kernel of the product gives
the extra dimension obstruction. To attain a prescribed pair, choose the image of the right
factor inside the kernel of the product and prescribe the action of the left factor on it.
-/

open Module LinearMap

namespace SquareZeroProduct

section

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Every intermediate dimension is realized by a subspace in the interval `[A, B]`. -/
private theorem between [FiniteDimensional K V] (A B : Submodule K V) (k : ℕ)
    (hAB : A ≤ B) (ha : finrank K A ≤ k) (hb : k ≤ finrank K B) :
    ∃ M : Submodule K V, A ≤ M ∧ M ≤ B ∧ finrank K M = k := by
  induction k, ha using Nat.le_induction with
  | base => exact ⟨A, le_rfl, hAB, rfl⟩
  | succ k _ ih =>
    obtain ⟨M, hAM, hMB, hM⟩ := ih (by omega)
    have hlt : M < B := lt_of_le_of_ne hMB (by rintro rfl; omega)
    obtain ⟨x, hxB, hxM⟩ := IsConcreteLE.exists_of_lt hlt
    refine ⟨M ⊔ Submodule.span K {x}, hAM.trans le_sup_left, sup_le hMB ?_, ?_⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxB)
    · rw [Submodule.finrank_sup_span_singleton hxM, hM]

/-- Two embeddings of a common space into spaces of equal finite dimension differ by a
linear equivalence of their codomains. -/
private theorem exists_equiv_comp_eq [FiniteDimensional K V] [FiniteDimensional K W]
    (f : U →ₗ[K] V) (g : U →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Injective g)
    (hdim : finrank K V = finrank K W) : ∃ e : V ≃ₗ[K] W, ∀ u, e (f u) = g u := by
  let ef := LinearEquiv.ofInjective f hf
  let eg := LinearEquiv.ofInjective g hg
  let r := ef.symm.trans eg
  obtain ⟨P, hP⟩ := (LinearMap.range f).exists_isCompl
  obtain ⟨Q, hQ⟩ := (LinearMap.range g).exists_isCompl
  have hPQ : finrank K P = finrank K Q := by
    have := Submodule.finrank_add_eq_of_isCompl hP
    have := Submodule.finrank_add_eq_of_isCompl hQ
    have := r.finrank_eq
    omega
  let c : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq P Q hPQ
  let s := (LinearMap.range f).prodEquivOfIsCompl P hP
  let t := (LinearMap.range g).prodEquivOfIsCompl Q hQ
  refine ⟨(s.symm.trans (r.prodCongr c)).trans t, fun u ↦ ?_⟩
  have hu : s.symm (f u) = (ef u, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hP (ef u)
  change t ((r.prodCongr c) (s.symm (f u))) = g u
  rw [hu]
  simp [r, t, eg]

end

/-- Necessary rank bounds for a product of two square-zero endomorphisms. -/
private theorem finrank_bounds_of_mul_sq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T B C : Module.End K V)
    (hT : T = B * C) (hB : B ^ 2 = 0) (hC : C ^ 2 = 0) :
    finrank K (range T) ≤ finrank K (range B) ∧
    finrank K (range T) ≤ finrank K (range C) ∧
    2 * finrank K (range B) ≤ finrank K V ∧
    2 * finrank K (range C) ≤ finrank K V ∧
    2 * finrank K (range T) + finrank K (range T ⊓ ker T : Submodule K V) ≤ finrank K V := by
  have hcomp : T = B.comp C := hT
  have hTB : range T ≤ range B := hcomp ▸ range_comp_le_range C B
  have hTC : finrank K (range T) ≤ finrank K (range C) := by
    rw [hcomp, range_comp]
    exact Submodule.finrank_map_le B (range C)
  have sqKer (F : Module.End K V) (hF : F ^ 2 = 0) : range F ≤ ker F :=
    range_le_ker_iff.mpr (by
      change F * F = 0
      rw [← pow_two, hF])
  have halfRank (F : Module.End K V) (hF : F ^ 2 = 0) :
      2 * finrank K (range F) ≤ finrank K V := by
    have := Submodule.finrank_mono (sqKer F hF)
    have := F.finrank_range_add_finrank_ker
    omega
  refine ⟨Submodule.finrank_mono hTB, hTC, halfRank B hB, halfRank C hC, ?_⟩
  let D := B.comp (ker T).subtype
  -- Every C x belongs to ker T, so restricting B to ker T still reaches T x.
  have hCT : ker C ≤ ker T := by
    intro x hx
    change T x = 0
    rw [hcomp, comp_apply, mem_ker.mp hx, map_zero]
  have hTD : range T ≤ range D := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨C x, hCT (sqKer C hC ⟨x, rfl⟩)⟩, LinearMap.congr_fun hcomp.symm x⟩
  -- The intersection embeds in ker D by leaving the underlying vector unchanged.
  let j : (range T ⊓ ker T : Submodule K V) →ₗ[K] ker D :=
    (Submodule.inclusion inf_le_right).codRestrict (ker D)
      (fun x => sqKer B hB (hTB x.property.1))
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : ker D => ((z : ker T) : V)) h)
  have := LinearMap.finrank_le_finrank_of_injective hj
  have := Submodule.finrank_mono hTD
  have := D.finrank_range_add_finrank_ker
  have := T.finrank_range_add_finrank_ker
  omega

/-- Geometric flags for factoring a map by square-zero maps of ranks `p` and `q`. -/
private theorem exists_prescribed_rank_square_zero_flags
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : Module.End K V) (p q : ℕ)
    (hp : finrank K (LinearMap.range T) ≤ p) (hq : finrank K (LinearMap.range T) ≤ q)
    (hp' : 2 * p ≤ finrank K V) (hq' : 2 * q ≤ finrank K V)
    (hgap : 2 * finrank K (LinearMap.range T) +
      finrank K (LinearMap.range T ⊓ LinearMap.ker T : Submodule K V) ≤ finrank K V) :
    ∃ U J Z P : Submodule K V,
      U ≤ LinearMap.ker T ∧ J ≤ LinearMap.ker T ∧ Disjoint U Z ∧ J ≤ Z ∧ P ≤ Z ∧
      LinearMap.range T ≤ P ∧ finrank K U = finrank K (LinearMap.range T) ∧
      finrank K J = q - finrank K (LinearMap.range T) ∧ finrank K P = p ∧
      finrank K Z + p = finrank K V := by
  let I := LinearMap.range T
  let N := LinearMap.ker T
  change finrank K I ≤ p at hp
  change finrank K I ≤ q at hq
  change 2 * finrank K I + finrank K (I ⊓ N : Submodule K V) ≤ finrank K V at hgap
  have hRN : finrank K I + finrank K N = finrank K V := T.finrank_range_add_finrank_ker
  -- Inside N, take a complement C to I ⊓ N, then shrink C to dimension rank(T).
  obtain ⟨C, hSC, hSCN⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (inf_le_right : I ⊓ N ≤ N)
  have hCN : C ≤ N := hSCN ▸ le_sup_right
  have hCdim := Submodule.finrank_sup_add_finrank_inf_eq (I ⊓ N) C
  rw [hSCN, hSC.eq_bot, finrank_bot, add_zero] at hCdim
  obtain ⟨U, _, hUC, hUdim⟩ := between ⊥ C (finrank K I) bot_le (by simp) (by omega)
  have hUN := hUC.trans hCN
  have hIU : Disjoint I U := by
    apply disjoint_iff_inf_le.mpr
    exact (le_inf (le_inf inf_le_left (inf_le_right.trans hUN))
      (inf_le_right.trans hUC)).trans hSC.le_bot
  -- Extend I to a complement F of U. Restricting the splitting to N gives room for J.
  obtain ⟨F, hIF, hFU⟩ := hIU.exists_isCompl
  have hFdim := Submodule.finrank_add_eq_of_isCompl hFU
  have hsplit : U ⊔ (F ⊓ N) = N := by
    rw [← sup_inf_assoc_of_le F hUN, hFU.symm.sup_eq_top, top_inf_eq]
  have hd : Disjoint U (F ⊓ N) := hFU.symm.disjoint.mono_right inf_le_left
  have hFNdim := Submodule.finrank_sup_add_finrank_inf_eq U (F ⊓ N)
  rw [hsplit, hd.eq_bot, finrank_bot, add_zero] at hFNdim
  obtain ⟨J, _, hJ, hJdim⟩ := between ⊥ (F ⊓ N) (q - finrank K I) bot_le (by simp) (by omega)
  -- First extend I ⊔ J inside F to codimension p; only then choose the p-plane inside it.
  have hIJdim := Submodule.finrank_add_le_finrank_add_finrank I J
  obtain ⟨Z, hIJZ, hZF, hZdim⟩ := between (I ⊔ J) F (finrank K V - p)
    (sup_le hIF (hJ.trans inf_le_left)) (by omega) (by omega)
  obtain ⟨P, hIP, hPZ, hPdim⟩ := between I Z p (le_sup_left.trans hIJZ) hp (by omega)
  exact ⟨U, J, Z, P, hUN, hJ.trans inf_le_right, hFU.symm.disjoint.mono_right hZF,
    le_sup_right.trans hIJZ, hPZ, hIP, hUdim, hJdim, hPdim, by omega⟩

/-- Interpolate the inverse of `e` on `U` by a square-zero endomorphism of rank `p`. -/
private theorem exists_left_squareZero_of_interpolation
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : Module.End K V) (U J Z P : Submodule K V) (e : LinearMap.range T ≃ₗ[K] U)
    (hUZ : Disjoint U Z) (hJZ : J ≤ Z) (hPZ : P ≤ Z) (hIP : LinearMap.range T ≤ P)
    {p : ℕ} (hP : finrank K P = p) (hz : finrank K Z + p = finrank K V) :
    ∃ B : Module.End K V, B * B = 0 ∧ finrank K (LinearMap.range B) = p ∧
      (∀ u : U, B (u : V) = (e.symm u : V)) ∧ ∀ j ∈ J, B j = 0 := by
  let f := Z.mkQ.comp U.subtype
  let g := (Submodule.inclusion hIP).comp e.symm.toLinearMap
  have hf : Function.Injective f := by
    intro u v huv
    have hz' : (u : V) - (v : V) ∈ Z := (Submodule.Quotient.eq Z).mp huv
    exact Subtype.ext (sub_eq_zero.mp <|
      Submodule.disjoint_def.mp hUZ _ (U.sub_mem u.property v.property) hz')
  have hg : Function.Injective g := (Submodule.inclusion_injective hIP).comp e.symm.injective
  have hdim : finrank K (V ⧸ Z) = finrank K P := by
    have := Z.finrank_quotient_add_finrank
    omega
  obtain ⟨a, ha⟩ := exists_equiv_comp_eq f g hf hg hdim
  let B : Module.End K V := P.subtype.comp (a.toLinearMap.comp Z.mkQ)
  have hker : LinearMap.ker B = Z := by
    ext x
    change ((a (Z.mkQ x) : P) : V) = 0 ↔ x ∈ Z
    simp [Submodule.mkQ_apply]
  have hrange : LinearMap.range B = P := by
    have hsurj : Function.Surjective (a.toLinearMap.comp Z.mkQ) :=
      a.surjective.comp Z.mkQ_surjective
    exact (LinearMap.range_comp_of_range_eq_top P.subtype (LinearMap.range_eq_top.mpr hsurj)).trans
      (Submodule.range_subtype P)
  refine ⟨B, LinearMap.range_le_ker_iff.mp ?_, hrange ▸ hP, ?_, ?_⟩
  · rwa [hrange, hker]
  · intro u
    exact congrArg (fun y : P => (y : V)) (ha u)
  · intro j hj
    exact LinearMap.mem_ker.mp (hker ▸ hJZ hj)

/-- A square-zero right factor of prescribed rank, with its value fixed modulo `J`. -/
private theorem exists_squareZero_rightFactor
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : Module.End K V) (U J : Submodule K V)
    (hU : U ≤ LinearMap.ker T) (hJ : J ≤ LinearMap.ker T) (hUJ : Disjoint U J)
    (e : LinearMap.range T ≃ₗ[K] U) {q : ℕ}
    (hq : finrank K U + finrank K J = q) (hroom : 2 * q ≤ finrank K V) :
    ∃ C : Module.End K V, C * C = 0 ∧ finrank K (LinearMap.range C) = q ∧
      ∀ x : V, ∃ j ∈ J, C x = ((e (T.rangeRestrict x) : U) : V) + j := by
  let N := LinearMap.ker T
  let D := U ⊔ J
  have hDN : D ≤ N := sup_le hU hJ
  have hD : finrank K D = q := by
    rw [← hq, ← Submodule.finrank_sup_add_finrank_inf_eq, hUJ.eq_bot, finrank_bot, add_zero]
  let S := D.comap N.subtype
  have hS : finrank K S = q := (Submodule.comapSubtypeEquivOfLe hDN).finrank_eq.trans hD
  have hdim : finrank K J ≤ finrank K (N ⧸ S) := by
    have hquot := S.finrank_quotient_add_finrank
    have hnull : finrank K (LinearMap.range T) + finrank K N = finrank K V :=
      T.finrank_range_add_finrank_ker
    rw [hS] at hquot
    rw [e.finrank_eq] at hnull
    omega
  -- Split an injection in the opposite direction to get a surjection onto J.
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hdim
  have hleft := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)
  let F : N →ₗ[K] J := i.leftInverse.comp S.mkQ
  have hF : Function.Surjective F := (Function.LeftInverse.surjective hleft).comp S.mkQ_surjective
  obtain ⟨G, hext⟩ := F.exists_extend
  have hG (z : N) : G (z : V) = F z := LinearMap.congr_fun hext z
  have hGD (x : V) (hx : x ∈ D) : G x = 0 := by
    let z : N := ⟨x, hDN hx⟩
    change G (z : V) = 0
    rw [hG]
    change i.leftInverse (S.mkQ z) = 0
    rw [show S.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]
  let A : V →ₗ[K] U := e.toLinearMap.comp T.rangeRestrict
  have hA (z : N) : A (z : V) = 0 := by
    change e (T.rangeRestrict (z : V)) = 0
    rw [show T.rangeRestrict (z : V) = 0 from Subtype.ext z.property, map_zero]
  have hAs : Function.Surjective A := e.surjective.comp T.surjective_rangeRestrict
  let C : Module.End K V := U.subtype.comp A + J.subtype.comp G
  have hC (x : V) : C x = (A x : V) + (G x : V) := rfl
  have hCD (x : V) : C x ∈ D :=
    (hC x) ▸ Submodule.add_mem_sup (A x).property (G x).property
  have hkill (x : V) (hx : x ∈ D) : C x = 0 := by
    rw [hC, hA ⟨x, hDN hx⟩, hGD x hx]; simp
  have hrange : LinearMap.range C = D := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hCD x
    · intro y hy
      obtain ⟨u, hu, j, hj, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨x, hx⟩ := hAs ⟨u, hu⟩
      -- A kernel correction changes the J-component without changing the U-component.
      obtain ⟨z, hz⟩ := hF (⟨j, hj⟩ - G x)
      refine ⟨x + (z : V), ?_⟩
      simp [hC, hx, hA z, hG z, hz]
  refine ⟨C, LinearMap.ext (fun x ↦ hkill (C x) (hCD x)), hrange ▸ hD, ?_⟩
  exact fun x ↦ ⟨(G x : V), (G x).property, hC x⟩

end SquareZeroProduct

namespace Module.End
open LinearMap SquareZeroProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Products of square-zero endomorphisms with prescribed ranks.**
Let $T$ have rank $r$ on an $n$-dimensional space over any field, and put
$s=\dim(\operatorname{im} T\cap\ker T)$. For natural numbers $p,q$, there exist endomorphisms
$B,C$ with $B^2=C^2=0$, $BC=T$, and ranks $p,q$, respectively, exactly when $2r+s\le n$
and each of $p$ and $q$ lies between $r$ and $\lfloor n/2\rfloor$, inclusive.

Source: J. D. Botha, *Square-zero factorization of matrices*, Linear Algebra Appl. 488 (2016),
71–85, Theorem 3 (not read; unverified), as restated in C. J. Hattingh, *A note on products of
quadratic matrices of singular type*, arXiv:1902.03584, Section 1. -/
public theorem exists_mul_squareZero_iff_prescribedRanks (T : End K V) (p q : ℕ) :
    (∃ B C : End K V, B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ B * C = T ∧
      finrank K (range B) = p ∧ finrank K (range C) = q) ↔
      finrank K (range T) ≤ p ∧ finrank K (range T) ≤ q ∧
        2 * p ≤ finrank K V ∧ 2 * q ≤ finrank K V ∧
        2 * finrank K (range T) + finrank K (range T ⊓ ker T : Submodule K V) ≤ finrank K V := by
  constructor
  · rintro ⟨B, C, hB, hC, hT, rfl, rfl⟩
    exact finrank_bounds_of_mul_sq_zero T B C hT.symm hB hC
  · rintro ⟨hp, hq, hp', hq', hgap⟩
    obtain ⟨U, J, Z, P, hU, hJ, hUZ, hJZ, hPZ, hIP, hUdim, hJdim, hPdim, hZdim⟩ :=
      exists_prescribed_rank_square_zero_flags T p q hp hq hp' hq' hgap
    let e := LinearEquiv.ofFinrankEq (range T) U hUdim.symm
    obtain ⟨B, hB, hrB, hBu, hBj⟩ :=
      exists_left_squareZero_of_interpolation T U J Z P e hUZ hJZ hPZ hIP hPdim hZdim
    obtain ⟨C, hC, hrC, hCx⟩ := exists_squareZero_rightFactor T U J hU hJ
      (hUZ.mono_right hJZ) e (q := q) (by omega) hq'
    refine ⟨B, C, by rwa [pow_two], by rwa [pow_two], LinearMap.ext fun x => ?_, hrB, hrC⟩
    obtain ⟨j, hj, hx⟩ := hCx x
    change B (C x) = T x
    rw [hx, map_add, hBu, hBj j hj, add_zero, e.symm_apply_apply]
    rfl

/-- **When an operator is a product of two square-zero maps.**
On a finite-dimensional vector space over any field, an endomorphism $T$ is a product of two
square-zero endomorphisms if and only if the sum of its rank and the dimension of
$\operatorname{im}T\cap\ker T$ is at most its nullity. No condition is placed on the factor
ranks in this equivalence.

Source: J. D. Botha, *Square-zero factorization of matrices*, Linear Algebra Appl. 488 (2016),
71–85, Introduction, item (ii), p. 72, states this criterion for square matrices over any field;
see also its Theorem 3 (not read; unverified). -/
public theorem exists_mul_squareZero_iff_finrank (T : End K V) :
    (∃ B C : End K V, B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ B * C = T) ↔
      finrank K (range T) + finrank K (range T ⊓ ker T : Submodule K V) ≤ finrank K (ker T) := by
  have hdim := T.finrank_range_add_finrank_ker
  constructor
  · rintro ⟨B, C, hB, hC, hT⟩
    obtain ⟨_, _, _, _, hgap⟩ := finrank_bounds_of_mul_sq_zero T B C hT.symm hB hC
    omega
  · intro h
    let r := finrank K (range T)
    have hb : 2 * r ≤ finrank K V := by dsimp [r]; omega
    obtain ⟨B, C, hB, hC, hBC, _, _⟩ := (T.exists_mul_squareZero_iff_prescribedRanks r r).mpr
      ⟨le_rfl, le_rfl, hb, hb, by omega⟩
    exact ⟨B, C, hB, hC, hBC⟩

end Module.End
