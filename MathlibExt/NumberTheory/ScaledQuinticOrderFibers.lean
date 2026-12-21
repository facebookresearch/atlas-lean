/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# Reducing scaled generators of a quintic order

Scaling a power basis by $c$ scales its successive basis vectors by $1,c,c^2,c^3,c^4$.
The fiber map still sends the new generator to $c$ times the original generator. In
characteristic five this distinguishes a change of coordinates from a collapse to constants.
-/

namespace MetaMathlibExt
open Polynomial AdjoinRoot Module Ideal
noncomputable section

/-- **The polynomial** $f_c=X^5+7cX^4+3c^3X^2-c^4X+c^5$. For $c=7$ and $c=5$ the source gives
it as the minimal polynomial of $ca$, where $a$ is a root of $f_1$. -/
public def steinScaledQuintic {R : Type*} [CommRing R] (c : R) : R[X] :=
  X ^ 5 + C (7 * c) * X ^ 4 + C (3 * c ^ 3) * X ^ 2 - C (c ^ 4) * X + C (c ^ 5)
local notation "O(" c ")" => AdjoinRoot (steinScaledQuintic c)
private lemma mon {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
  (steinScaledQuintic c).Monic := by
  unfold steinScaledQuintic; monicity!
private lemma degree {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
  (steinScaledQuintic c).natDegree = 5 := by
  unfold steinScaledQuintic; compute_degree!
private def basis {R : Type*} [CommRing R] [Nontrivial R] (c : R) : Basis (Fin 5) R O(c) :=
  (powerBasis' (mon c)).basis.reindex (finCongr (degree c))
private lemma basis_apply {R : Type*} [CommRing R] [Nontrivial R] (c : R) (i : Fin 5) :
    basis c i = (root (steinScaledQuintic c)) ^ i.val := by simp [basis, PowerBasis.coe_basis]; rfl

/-- The change of generator, both over the integers and in their residue fields. -/
public def steinQuinticScale {R : Type*} [CommRing R] (c : R) : O(c) →ₐ[R] O((1:R)) := by
  let f := steinScaledQuintic (1:R)
  apply liftAlgHom (steinScaledQuintic c) (Algebra.ofId _ _) (of f c * root f)
  change (steinScaledQuintic c).eval₂ (of f) (of f c * root f) = 0
  have H := eval₂_root f
  change (steinScaledQuintic (1:R)).eval₂ (of f) (root f) = 0 at H
  simp only [steinScaledQuintic, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_C] at H ⊢
  simp only [mul_one, one_pow, map_mul, map_pow, map_one, map_ofNat] at H ⊢
  change _ = 0; linear_combination (of f c) ^ 5 * H
private lemma scale_root {R : Type*} [CommRing R] (c : R) :
    steinQuinticScale c (root (steinScaledQuintic c)) = of (steinScaledQuintic (1:R)) c *
      root _ := by
  unfold steinQuinticScale; rw [liftAlgHom_root]
private lemma scale_basis {R : Type*} [CommRing R] [Nontrivial R] (c : R) (i : Fin 5) :
    steinQuinticScale c (basis c i) = c ^ i.val • basis (1:R) i := by
  simp only [basis_apply, map_pow, scale_root, mul_pow, Algebra.smul_def, map_pow]; rfl

private lemma diagIndex (c : ℤ) (hc : c ≠ 0) :
  (steinQuinticScale c).toAddMonoidHom.range.index = c.natAbs ^ 10 := by
  classical
  let f := (steinQuinticScale c).toLinearMap
  have diag : LinearMap.toMatrix (basis c) (basis (1 : ℤ)) f = Matrix.diagonal (fun i :
    Fin 5 ↦ c ^ i.val) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (basis (1 : ℤ)).repr (steinQuinticScale c (basis c j)) i = _
    rw [scale_basis, map_smul, Finsupp.smul_apply, Basis.repr_self_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have inject : Function.Injective f := by
    intro x y h; apply (basis c).repr.injective; ext i
    have eq := congrArg (fun z ↦ (basis (1 : ℤ)).repr z i) h
    have coeff (w) : (basis (1 : ℤ)).repr (f w) i = c ^ i.val * (basis c).repr w i := by
      have E := congrFun (LinearMap.toMatrix_mulVec_repr (basis c) (basis (1 : ℤ)) f w) i
      rw [diag, Matrix.mulVec_diagonal] at E; exact E.symm
    rw [coeff, coeff] at eq; exact mul_left_cancel₀ (pow_ne_zero _ hc) eq
  let E := LinearEquiv.ofInjective f inject
  let N := (steinQuinticScale c).toAddMonoidHom.range
  let B : Basis (Fin 5) ℤ N := (basis c).map E
  rw [AddSubgroup.index_eq_natAbs_det (basis (1 : ℤ)) N B, Basis.det_apply]
  have M : (basis (1 : ℤ)).toMatrix (fun i ↦ (B i : O((1 : ℤ)))) =
      LinearMap.toMatrix (basis c) (basis (1 : ℤ)) f := by
    ext i j; change (basis (1 : ℤ)).repr ((B j):O((1 : ℤ))) i = _
    rw [LinearMap.toMatrix_apply]; rfl
  rw [M]
  rw [diag, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ, Int.natAbs_mul, Int.natAbs_pow]; ring

local notation "k" => ZMod 5
private instance steinQuinticFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma image_basis (c : k) (hc : c ≠ 0) : Function.Bijective (steinQuinticScale c) := by
  have onto : Function.Surjective (steinQuinticScale c) := by
    intro x; refine ⟨∑ i, ((basis (1:k)).repr x i / c ^ i.val) • basis c i, ?_⟩
    rw [map_sum]; conv_rhs => rw [←(basis (1:k)).sum_repr x]
    apply Finset.sum_congr rfl
    intro i _; rw [map_smul, scale_basis, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hc)]
  let : Finite O(c) := Finite.of_equiv (Fin 5 → k) (basis c).equivFun.symm.toEquiv
  let e := (basis c).equivFun.trans (basis (1:k)).equivFun.symm
  exact ⟨(Finite.injective_iff_surjective_of_equiv e.toEquiv).2 onto, onto⟩

private def constantPart : O((0:k)) →ₐ[k] k :=
  liftAlgHom _ (Algebra.ofId _ _) 0 (by simp [steinScaledQuintic])
private lemma constant_eq : steinQuinticScale (0:k) = (Algebra.ofId k O((1:k))).comp
  constantPart := by
  apply AdjoinRoot.algHom_ext; simp [constantPart, scale_root]
private lemma zeroKer : RingHom.ker constantPart.toRingHom = span {root (steinScaledQuintic
  (0:k))} := by
  apply le_antisymm
  · intro x hx; obtain ⟨f, rfl⟩ := mk_surjective x
    have z : f.coeff 0 = 0 := by simpa [constantPart, eval₂_at_apply, eval_zero] using hx
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr z
    rw [hg, map_mul, mk_X]; exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)
  · rw [span_singleton_le_iff_mem]; rw [RingHom.mem_ker]; simp [constantPart]

private def residueFactor (i : Fin 3) : k[X] := ![X + 2, X + 3, X ^ 2 + 4 * X + 2] i
private lemma uniqueFactors (i : Fin 3) : Irreducible (residueFactor i) := by
  fin_cases i
  · apply irreducible_of_degree_eq_one; dsimp [residueFactor]; compute_degree!
  · apply irreducible_of_degree_eq_one; dsimp [residueFactor]; compute_degree!
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · have H : (residueFactor 2).natDegree = 2 := by dsimp [residueFactor]; compute_degree!
      simp [H]
    · intro x; simpa [residueFactor, IsRoot] using (by decide : ∀ z : k, z ^ 2 + 4 * z + 2 ≠ 0) x
private lemma factorProd : steinScaledQuintic (1:k) = residueFactor 0 * residueFactor 1 ^ 2 *
  residueFactor 2 := by
  simp [residueFactor, steinScaledQuintic]; ring_nf; reduce_mod_char; simp only [C_ofNat]; ring
private lemma divides (i : Fin 3) : residueFactor i ∣ steinScaledQuintic (1:k) := by
  rw [factorProd]; fin_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
  · exact dvd_mul_left ..
private def prMap (i : Fin 3) : O((1:k)) →+* AdjoinRoot (residueFactor i) :=
  AdjoinRoot.map (RingHom.id _) _ _ (by simpa using divides i)
private lemma prMap_mk (i : Fin 3) (f : k[X]) : prMap i (mk _ f) = mk _ f := by
  rw [prMap, AdjoinRoot.map, AdjoinRoot.lift_mk]; simp only [RingHomCompTriple.comp_eq]
  exact (AdjoinRoot.aeval_eq ..)
private lemma primeTable : ∃ P : Fin 3 → Ideal O((1:k)), Function.Injective P ∧
    ∀ I : Ideal O((1:k)), I.IsPrime ↔ ∃ i, P i = I := by
  let P (i : Fin 3) := RingHom.ker (prMap i)
  have sur (i) : Function.Surjective (prMap i) := by
    intro x; obtain ⟨p, rfl⟩ := mk_surjective x; exact ⟨_, prMap_mk i p⟩
  have maximal (i) : (P i).IsMaximal := by
    have hi : Fact (Irreducible (residueFactor i)) := ⟨uniqueFactors i⟩
    exact RingHom.ker_isMaximal_of_surjective (prMap i) (sur i)
  have criterion (i) (f : k[X]) : mk _ f ∈ P i ↔ residueFactor i ∣ f := by
    change prMap i _ = 0 ↔ _; rw [prMap_mk, AdjoinRoot.mk_eq_zero]
  have neq : Function.Injective residueFactor := by
    intro i j he
    have A := congrArg (Polynomial.eval (0:k)) he; have B := congrArg (Polynomial.eval (1:k)) he
    fin_cases i <;> fin_cases j <;> first | rfl | (
      norm_num [residueFactor] at A B
      first | exact False.elim (of_decide_eq_false rfl A)
            | exact False.elim (of_decide_eq_false rfl B))
  have monic (i) : (residueFactor i).Monic := by fin_cases i <;> dsimp [residueFactor] <;> monicity!
  refine ⟨P, ?_, ?_⟩
  · intro i j he; apply neq; apply eq_of_monic_of_associated (monic i) (monic j)
    apply (uniqueFactors i).associated_of_dvd (uniqueFactors j)
    apply (criterion i _).mp; rw [he]; exact (criterion j _).mpr dvd_rfl
  · intro I; constructor
    · intro hi; have m (i) : P i = span {mk _ (residueFactor i)} := by
        apply le_antisymm
        · intro y hy; obtain ⟨f, rfl⟩ := mk_surjective y; obtain ⟨g, rfl⟩ := (criterion i f).mp hy
          rw [map_mul]; exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)
        · rw [span_singleton_le_iff_mem]; exact (criterion i _).mpr dvd_rfl
      have vanish : mk (steinScaledQuintic (1:k)) (residueFactor 0) * mk _
        (residueFactor 1) ^ 2 * mk _ (residueFactor 2) ∈ I := by
          rw [←map_pow, ←map_mul, ←map_mul, ←factorProd, AdjoinRoot.mk_self]; exact I.zero_mem
      obtain hab|hc := hi.mem_or_mem vanish
      · obtain ha|hb := hi.mem_or_mem hab
        · exact ⟨0, (maximal 0).eq_of_le hi.ne_top (by rw [m, span_singleton_le_iff_mem]; exact ha)⟩
        · refine ⟨1, (maximal 1).eq_of_le hi.ne_top ?_⟩
          rw [m, span_singleton_le_iff_mem]; exact hi.mem_of_pow_mem _ hb
      · exact ⟨2, (maximal 2).eq_of_le hi.ne_top (by rw [m, span_singleton_le_iff_mem]; exact hc)⟩
    · rintro ⟨i, rfl⟩; exact (maximal i).isPrime

/-- Reduction of the integer power-order presentation modulo five. -/
public def steinQuinticReduction (c : ℤ) : O(c) →+* O((c:k)) :=
  AdjoinRoot.map (Int.castRingHom k) _ _ (by
    apply dvd_of_eq; unfold steinScaledQuintic; rw [Polynomial.map_add]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, map_mul, map_pow, map_ofNat]; rfl)
private lemma reduction_basis (c : ℤ) (i : Fin 5) : steinQuinticReduction c (basis c i) =
  basis (c:k) i := by
  simp [steinQuinticReduction, basis_apply]
private lemma reduction_coords (c : ℤ) (x : O(c)) (i : Fin 5) :
    (basis (c:k)).repr (steinQuinticReduction c x) i = (((basis c).repr x i : ℤ):k) := by
  have h := (basis c).sum_repr x
  conv_lhs => rw [←h]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  have term (j : Fin 5) : steinQuinticReduction c (((basis c).repr x j) • basis c j) =
      (((basis c).repr x j:k)) • basis (c:k) j := by
    rw [zsmul_eq_mul, map_mul, map_intCast, reduction_basis, Algebra.smul_def]; simp
  simp_rw [term, map_smul, Finsupp.smul_apply, Basis.repr_self_apply]; simp
private lemma reduction_fiber (c : ℤ) : Function.Surjective (steinQuinticReduction c) ∧
    RingHom.ker (steinQuinticReduction c) = span {(5:O(c))} := by
  constructor
  · intro x; refine ⟨∑ i, (((basis (c:k)).repr x i).val : ℤ) • basis c i, ?_⟩
    rw [map_sum]; conv_rhs => rw [←(basis (c:k)).sum_repr x]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, reduction_basis, zsmul_eq_mul, Algebra.smul_def]
    congr 1
    let y := (basis (c:k)).repr x i
    exact (map_natCast (of (steinScaledQuintic (c:k))) y.val).symm.trans
      (congrArg (of (steinScaledQuintic (c:k))) (ZMod.natCast_zmod_val y))
  · ext x; rw [RingHom.mem_ker, mem_span_singleton]; constructor
    · intro H
      have div (i) : (5 : ℤ) ∣ (basis c).repr x i := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        (by rw [←reduction_coords, H, map_zero, Finsupp.zero_apply])
      choose t ht using div
      refine ⟨∑ i, t i • basis c i, ?_⟩; conv_lhs => rw [←(basis c).sum_repr x]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; rw [ht]; simp [zsmul_eq_mul, mul_assoc]
    · rintro ⟨y, rfl⟩
      have h5 : (5:O((c:k))) = 0 := (map_ofNat (of (steinScaledQuintic (c:k))) 5).symm.trans
        ((show (5:k) = 0 by decide) ▸ map_zero _)
      rw [map_mul,map_ofNat,h5,zero_mul]

/-- **Scaling by five merges the primes of a quintic order that scaling by seven separates.**
Let $a$ be a root of $X^5+7X^4+3X^2-X+1$, and for an integer $c$ let
$f_c=X^5+7cX^4+3c^3X^2-c^4X+c^5$; for $c=7$ and $c=5$ this is the minimal polynomial of $ca$
given in the source. The orders $\mathbb Z[7a]$ and
$\mathbb Z[5a]$ have index $7^{10}$ and $5^{10}$ in $\mathbb Z[a]$. Modulo $5$, $f_5\equiv X^5$, and
$\mathbb Z[5a]/5\to\mathbb Z[a]/5$ has image the constants and kernel the $4$-dimensional ideal
generated by $5a$, so all three primes of $\mathbb Z[a]$ above $5$ contract to that ideal. The map
$\mathbb Z[7a]/5\to\mathbb Z[a]/5$ is an isomorphism, so contraction distinguishes them.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*, November 14, 2012,
§4.2, pp. 54–55, <https://wstein.org/books/ant/ant.pdf#page=54>. The polynomials for $7a$
and $5a$ are given there; indices and fiber maps are derived. The factorization of $f_1$
modulo $5$ and the three primes of $\mathbb Z[a]$ above $5$ are in the source (§4.1.2,
pp. 51–52, and p. 54). -/
public theorem scaled_quintic_order_fibers_at_five :
    (∀ c : ℤ, ∃ q : O(c) →+* O((c:k)), Function.Surjective q ∧ RingHom.ker q = span {(5:O(c))} ∧
      q (root (steinScaledQuintic c)) = root (steinScaledQuintic (c:k)) ∧
      ∀ x, steinQuinticReduction 1 (steinQuinticScale c x) = steinQuinticScale (c:k) (q x)) ∧
    (∃ P : Fin 3 → Ideal O((1:k)), Function.Injective P ∧
      ∀ I : Ideal O((1:k)), I.IsPrime ↔ ∃ i, P i = I) ∧
    (steinQuinticScale (7 : ℤ)).toAddMonoidHom.range.index = 7 ^ 10 ∧
    (steinQuinticScale (5 : ℤ)).toAddMonoidHom.range.index = 5 ^ 10 ∧
    Function.Bijective (steinQuinticScale (7:k)) ∧ steinScaledQuintic (5:k) = X ^ 5 ∧
    (steinQuinticScale (5:k)).range = ⊥ ∧
    RingHom.ker (steinQuinticScale (5:k)).toRingHom = span {root (steinScaledQuintic (5:k))} ∧
    finrank k (LinearMap.ker (steinQuinticScale (5:k)).toLinearMap) = 4 ∧
    (∀ I : Ideal O((1:k)), I.IsPrime → I.comap (steinQuinticScale (5:k)).toRingHom =
      span {root (steinScaledQuintic (5:k))}) ∧
    Function.Injective (Ideal.comap (steinQuinticScale (7:k)).toRingHom) := by
  refine ⟨?_, primeTable, ?_⟩
  · intro c; refine ⟨steinQuinticReduction c, (reduction_fiber c).1, (reduction_fiber c).2, by
    simp [steinQuinticReduction], ?_⟩
    let f := (steinQuinticReduction 1).comp (steinQuinticScale c).toRingHom
    let g := (steinQuinticScale (c:k)).toRingHom.comp (steinQuinticReduction c)
    have eq : f = g := by
      apply AdjoinRoot.ringHom_ext
      · exact Subsingleton.elim ..
      · change steinQuinticReduction 1 (steinQuinticScale c (root _)) = _
        change steinQuinticReduction 1 (steinQuinticScale c (root _)) = steinQuinticScale
          (c:k) (steinQuinticReduction c (root _))
        simp only [scale_root, steinQuinticReduction, map_mul, AdjoinRoot.map_root,
          AdjoinRoot.map_of]; rfl
    exact DFunLike.congr_fun eq
  have z : (5:k) = 0 := by decide
  rw [z]
  let F := steinQuinticScale (0:k)
  let a := Algebra.ofId k O((1:k))
  let : Module.Free k O((1:k)) := Module.Free.of_basis (basis _)
  let : Nontrivial O((1:k)) := (basis (1:k)).equivFun.toEquiv.nontrivial
  have onto : Function.Surjective constantPart := fun x ↦ ⟨of _ x, by simp [constantPart]⟩
  let fin : Module.Finite k O((0:k)) := Module.Finite.of_basis (basis _)
  have ranges : F.range = ⊥ := by
    change F.range = a.range; ext x; constructor
    · rintro ⟨y, rfl⟩; exact ⟨constantPart y, congrFun (congrArg DFunLike.coe constant_eq.symm) y⟩
    · rintro ⟨t, rfl⟩; obtain ⟨y, rfl⟩ := onto t; exact ⟨y, congrFun (congrArg DFunLike.coe
      constant_eq) y⟩
  have kerEq : RingHom.ker F.toRingHom = span {root (steinScaledQuintic (0:k))} := by
    rw [←zeroKer]; ext x; simp [F, constant_eq, RingHom.mem_ker]
  have good := image_basis (7:k) (by decide)
  refine ⟨diagIndex 7 (by decide), diagIndex 5 (by decide), good, by simp [steinScaledQuintic],
    ranges, kerEq, ?_, ?_, Ideal.comap_injective_of_surjective _ good.2⟩
  · have H := LinearMap.finrank_range_add_finrank_ker F.toLinearMap
    have dim := finrank_eq_card_basis (basis (0:k)); simp only [Fintype.card_fin] at dim
    have one : finrank k (LinearMap.range F.toLinearMap) = 1 := by
      change finrank k F.range.toSubmodule = 1; rw [ranges]; simp
    rw [one, dim] at H; exact Nat.add_left_cancel (show 1 + _ = 1 + 4 from H)
  · intro I hp; rw [←kerEq]; ext x; change F x ∈ I ↔ F x = 0
    rw [show F = a.comp constantPart from constant_eq]; simp only [AlgHom.comp_apply]; constructor
    · intro hx; by_contra hn
      have H : constantPart x ≠ 0 := by rintro h; simp [h] at hn
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem I hx ((isUnit_iff_ne_zero.mpr H).map a))
    · rintro h; rw [h]; exact I.zero_mem

end
end MetaMathlibExt
