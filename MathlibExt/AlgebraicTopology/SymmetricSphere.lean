/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.SymmetricProduct
public import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
public import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellAttachment
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Symmetric products of the two-sphere

The $n$-fold symmetric product of the Riemann sphere is complex projective $n$-space.
A configuration determines a polynomial up to scalar. Each finite root $a$ contributes $X-a$;
a point at infinity contributes no factor. The latter multiplicity is recorded by the drop in
degree. In homogeneous coordinates $[a:b]$ the factor is $bX-a$, which avoids selecting ordered
roots continuously. Padding at the pole appends a zero to the coefficient vector, so the
homeomorphisms identify the direct limits in topological spaces as well.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.K, Example 4K.4, printed p. 481.
  Hatcher writes the factors as $X+a$; here $a$ denotes the root rather than its negative.
-/

open Polynomial Topology Topology.SymmetricProduct
open scoped OnePoint LinearAlgebra.Projectivization Topology.SymmetricProduct

noncomputable section

namespace AlgebraicTopology.SymmetricSphere

local notation "O" => OnePoint ℂ
local notation "CP" n => ℙ ℂ (Fin (n + 1) → ℂ)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def toOpt (z : O) : Option ℂ := z
private def finitePart (s : Multiset O) : Multiset ℂ := s.filterMap toOpt
private def withInfinity (s : Multiset ℂ) (k : ℕ) : Multiset O :=
  s.map (fun z : ℂ ↦ (z : O)) + Multiset.replicate k ∞

private lemma finitePart_withInfinity (s : Multiset ℂ) (k : ℕ) :
    finitePart (withInfinity s k) = s := by
  unfold finitePart withInfinity; rw [Multiset.filterMap_add, Multiset.filterMap_map]
  change s.filterMap some + _ = s
  rw [Multiset.filterMap_some]
  suffices (Multiset.replicate k (∞ : O)).filterMap toOpt = 0 by rw [this, add_zero]
  induction k with
  | zero => rfl
  | succ k ih => rw [Multiset.replicate_succ, Multiset.filterMap_cons_none (f := toOpt) ∞ _ rfl, ih]

private lemma decompose (s : Multiset O) : ∃ k, s = withInfinity (finitePart s) k := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [withInfinity, finitePart]⟩
  | cons a s ih =>
    obtain ⟨k, hk⟩ := ih
    cases a using OnePoint.rec with
    | infty =>
      refine ⟨k + 1, ?_⟩; unfold withInfinity finitePart
      rw [Multiset.filterMap_cons_none (f := toOpt) (∞ : O) _ rfl, Multiset.replicate_succ,
        Multiset.add_cons]; exact congrArg (∞ ::ₘ ·) hk
    | coe a =>
      refine ⟨k, ?_⟩; unfold withInfinity finitePart
      rw [Multiset.filterMap_cons_some toOpt (a : O) s rfl, Multiset.map_cons, Multiset.cons_add]
      exact congrArg ((a : O) ::ₘ ·) hk

private lemma finitePart_injective {n : ℕ} (s t : Sym O n)
    (h : finitePart s.val = finitePart t.val) : s = t := by
  obtain ⟨i, hi⟩ := decompose s.val; obtain ⟨j, hj⟩ := decompose t.val
  have hc := s.prop.trans t.prop.symm
  rw [hi, hj] at hc
  simp only [withInfinity, Multiset.card_add, Multiset.card_map, Multiset.card_replicate, h] at hc
  exact Subtype.ext (hi.trans ((congrArg₂ withInfinity h (Nat.add_left_cancel hc)).trans hj.symm))

private def productPolynomial (s : Multiset O) : ℂ[X] := ((finitePart s).map fun a ↦ X - C a).prod

private lemma monic_product (s : Multiset O) : (productPolynomial s).Monic :=
  monic_multisetProd_X_sub_C _

private lemma roots_product (s : Multiset O) : (productPolynomial s).roots = finitePart s :=
  roots_multiset_prod_X_sub_C _

private lemma degree_bound (s : Multiset O) : (productPolynomial s).natDegree ≤ s.card := by
  obtain ⟨i, hi⟩ := decompose s
  have hc := congrArg Multiset.card hi
  simp only [withInfinity, Multiset.card_add, Multiset.card_map, Multiset.card_replicate] at hc
  rw [← IsAlgClosed.card_roots_eq_natDegree, roots_product]; omega

private def coeffs (n : ℕ) (p : ℂ[X]) : Fin (n + 1) → ℂ := fun i ↦ p.coeff i

private def bounded {n : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ n) : degreeLT ℂ (n + 1) :=
  ⟨p, mem_degreeLT.mpr (p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp))⟩

private lemma coeffs_inj {n : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : coeffs n p = coeffs n q) : p = q :=
  congrArg Subtype.val ((degreeLTEquiv ℂ (n + 1)).injective
    (show degreeLTEquiv ℂ (n + 1) (bounded p hp) = degreeLTEquiv ℂ (n + 1) (bounded q hq) from h))

private lemma coeffs_ne {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (hz : p ≠ 0) : coeffs n p ≠ 0 :=
  fun h ↦ hz (coeffs_inj hp (q := 0) (by simp) (h.trans (funext fun i ↦ (coeff_zero _).symm)))

private def point {n : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ n) (hz : p ≠ 0) : CP n :=
  Projectivization.mk ℂ (coeffs n p) (coeffs_ne hp hz)

private def coordinates {n : ℕ} (s : Sym O n) : CP n :=
  point (productPolynomial s.val) ((degree_bound s.val).trans_eq s.prop) (monic_product _).ne_zero

private lemma coordinates_injective {n : ℕ} : Function.Injective (coordinates (n := n)) := by
  intro s t h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have hsc : coeffs n (C a * productPolynomial t.val) = coeffs n (productPolynomial s.val) := by
    ext i; simpa only [coeffs, coeff_C_mul, Pi.smul_apply, smul_eq_mul] using congrFun ha i
  have hz : a ≠ 0 := by
    rintro rfl; rw [zero_smul] at ha
    exact coeffs_ne ((degree_bound s.val).trans_eq s.prop) (monic_product _).ne_zero ha.symm
  have he := coeffs_inj (p := C a * productPolynomial t.val) (q := productPolynomial s.val)
    (by rw [natDegree_C_mul hz]; exact (degree_bound t.val).trans_eq t.prop)
    ((degree_bound s.val).trans_eq s.prop) hsc
  apply finitePart_injective; rw [← roots_product, ← he, roots_C_mul _ hz, roots_product]

private def rootConfiguration (n : ℕ) (p : ℂ[X]) (h : p.natDegree ≤ n) : Sym O n :=
  ⟨withInfinity p.roots (n - p.natDegree), by
    simp [withInfinity, IsAlgClosed.card_roots_eq_natDegree, Nat.add_sub_of_le h]⟩

private lemma coordinates_roots {n : ℕ} (p : ℂ[X]) (h : p.natDegree ≤ n) (hz : p ≠ 0) :
    coordinates (rootConfiguration n p h) = point p h hz := by
  let s := rootConfiguration n p h
  have he : C p.leadingCoeff * productPolynomial s.val = p := by
    change C _ * ((finitePart (withInfinity _ _)).map _).prod = _
    rw [finitePart_withInfinity]; exact C_leadingCoeff_mul_prod_multiset_X_sub_C
      IsAlgClosed.card_roots_eq_natDegree
  apply (Projectivization.mk_eq_mk_iff' ..).mpr
  refine ⟨p.leadingCoeff⁻¹, ?_⟩; ext i
  change p.leadingCoeff⁻¹ * p.coeff i = (productPolynomial s.val).coeff i
  rw [inv_mul_eq_iff_eq_mul₀ (leadingCoeff_ne_zero.mpr hz), ← coeff_C_mul, he]

private lemma coordinates_surjective {n : ℕ} : Function.Surjective (coordinates (n := n)) := by
  intro v
  let P := (degreeLTEquiv ℂ (n + 1)).symm v.rep
  let p : ℂ[X] := P.val
  have hv : coeffs n p = v.rep := (degreeLTEquiv ℂ (n + 1)).apply_symm_apply _
  have hz : p ≠ 0 := by intro h; apply v.rep_ne_zero; rw [← hv, h]; ext; simp [coeffs]
  have hd := Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp P.prop))
  refine ⟨rootConfiguration n p hd, (coordinates_roots p hd hz).trans ?_⟩
  rw [← v.mk_rep]; unfold point; congr 1

private def factor (z : O) : ℂ[X] := z.elim 1 fun a ↦ X - C a

private lemma product_eq (s : Multiset O) : productPolynomial s = (s.map factor).prod := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    cases a using OnePoint.rec with
    | infty =>
      change ((Multiset.filterMap toOpt (∞ ::ₘ s)).map _).prod = 1 * _
      rw [Multiset.filterMap_cons_none (f := toOpt) ∞ _ rfl, one_mul]; rfl
    | coe z =>
      change ((Multiset.filterMap toOpt ((z : O) ::ₘ s)).map _).prod = (X - C z) * _
      rw [Multiset.filterMap_cons_some toOpt (z : O) s rfl, Multiset.map_cons, Multiset.prod_cons]
      rfl

private lemma product_unordered {n : ℕ} (a : Fin n → O) :
    productPolynomial (unordered a).val = ∏ i, factor (a i) := by
  rw [product_eq]
  change ((Finset.univ.val.map a).map factor).prod = _; rw [Multiset.map_map]; rfl

-- Pull back to nonzero homogeneous representatives; the finite product of these open quotient
-- maps is itself an open quotient map. No continuous selection or ordering of the roots is used.
private abbrev Rep := {v : Fin 2 → ℂ // v ≠ 0}
private def rootOf (v : Rep) : O :=
  (OnePoint.homeomorphProjectivization ℂ).symm (Projectivization.mk' ℂ v)

private lemma root_quotient : IsOpenQuotientMap rootOf :=
  (OnePoint.homeomorphProjectivization ℂ).symm.isOpenQuotientMap.comp
    Projectivization.isOpenQuotientMap_mk'

private def linearFactor (v : Rep) := C (v.val 1) * X - C (v.val 0)
private def scalar (v : Rep) : ℂ := if v.val 1 = 0 then -v.val 0 else v.val 1

private lemma scalar_ne (v : Rep) : scalar v ≠ 0 := by
  unfold scalar; split_ifs with h
  · apply neg_ne_zero.mpr; intro h₀; apply v.prop; ext i; fin_cases i <;> assumption
  · exact h

private lemma linearFactor_eq (v : Rep) : linearFactor v = C (scalar v) * factor (rootOf v) := by
  change _ = _ * factor ((OnePoint.equivProjectivization ℂ).symm
    (Projectivization.mk ℂ v.val v.prop))
  rw [OnePoint.equivProjectivization_symm_apply_mk]; unfold scalar linearFactor; split_ifs with h
  · change C _ * X - C _ = C _ * 1; simp [h]
  · change C _ * X - C _ = C _ * (X - C _); rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ h]

private def homogeneousProduct {n : ℕ} (v : Fin n → Rep) : ℂ[X] := ∏ i, linearFactor (v i)

private lemma homogeneousProduct_eq {n : ℕ} (v : Fin n → Rep) :
    homogeneousProduct v =
      C (∏ i, scalar (v i)) * productPolynomial (unordered (rootOf ∘ v)).val := by
  rw [homogeneousProduct, product_unordered, map_prod]
  simp only [linearFactor_eq, Finset.prod_mul_distrib, Function.comp_apply]

private lemma homogeneous_degree {n : ℕ} (v : Fin n → Rep) :
    (homogeneousProduct v).natDegree ≤ n := by
  rw [homogeneousProduct_eq,
    natDegree_C_mul (Finset.prod_ne_zero_iff.mpr fun i _ ↦ scalar_ne (v i))]
  exact (degree_bound _).trans_eq (unordered _).prop

private lemma homogeneous_ne {n : ℕ} (v : Fin n → Rep) : homogeneousProduct v ≠ 0 := by
  rw [homogeneousProduct_eq]
  exact mul_ne_zero (C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ scalar_ne (v i)))
    (monic_product _).ne_zero

private lemma continuous_coeff {n : ℕ} (k : ℕ) :
    Continuous (fun v : Fin n → Rep ↦ (homogeneousProduct v).coeff k) := by
  suffices h : ∀ s : Finset (Fin n), ∀ j, Continuous
      (fun v : Fin n → Rep ↦ (∏ i ∈ s, linearFactor (v i)).coeff j) from h _ k
  intro s; induction s using Finset.induction_on with
  | empty => intro j; simp only [Finset.prod_empty]; exact continuous_const
  | @insert i s hi ih =>
    intro j; simp only [Finset.prod_insert hi, coeff_mul]
    apply continuous_finsetSum; intro d _; apply Continuous.mul _ (ih d.2)
    have hv (l : Fin 2) : Continuous (fun v : Fin n → Rep ↦ (v i).val l) :=
      (continuous_apply l).comp (continuous_subtype_val.comp (continuous_apply i))
    simp only [linearFactor, coeff_sub, coeff_C_mul_X, coeff_C]; apply Continuous.sub <;>
      split_ifs <;> first | exact hv _ | exact continuous_const

private lemma coordinates_rep {n : ℕ} (v : Fin n → Rep) :
    coordinates (unordered (rootOf ∘ v)) = point (homogeneousProduct v) (homogeneous_degree v)
      (homogeneous_ne v) := by
  symm; apply (Projectivization.mk_eq_mk_iff' ..).mpr
  refine ⟨∏ i, scalar (v i), ?_⟩; ext i
  change _ * (productPolynomial _).coeff i = (homogeneousProduct v).coeff i
  rw [homogeneousProduct_eq, coeff_C_mul]

private lemma continuous_coordinates {n : ℕ} : Continuous (coordinates (n := n)) := by
  apply (isQuotientMap_unordered n).continuous_iff.mpr
  let q := Pi.map (fun _ : Fin n ↦ rootOf)
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.piMap fun _ ↦ root_quotient
  apply hq.isQuotientMap.continuous_iff.mpr
  change Continuous (fun v : Fin n → Rep ↦ coordinates (unordered (rootOf ∘ v)))
  simp_rw [coordinates_rep]; apply Projectivization.continuous_mk
  exact continuous_pi fun i ↦ continuous_coeff i.val

/-- **The finite symmetric powers of the Riemann sphere are projective spaces.**
For $n\ge0$, unordered $n$-tuples in $\mathbb C\cup\{\infty\}$ with the permutation quotient
topology form a space homeomorphic to $\mathbb{CP}^n$. Its homogeneous coordinates are the
coefficients in increasing order of the product of $X-a$ over all finite entries $a$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481. The affine parameter here is the root $a$;
Hatcher uses the parameter $-a$. The case $n=0$ is included. -/
public def rootHomeomorph (n : ℕ) : Sym O n ≃ₜ CP n :=
  let e := Equiv.ofBijective (coordinates (n := n)) ⟨coordinates_injective, coordinates_surjective⟩
  Continuous.homeoOfEquivCompactToT2 (f := e) continuous_coordinates

/-- **Homogeneous coordinates of a symmetric product, including infinite entries.**
Choose nonzero homogeneous representatives $[a_i:b_i]$ of the $n$ points on the projective line.
Their unordered tuple on the Riemann sphere maps to the coefficient line of
$\prod_i(b_i X-a_i)$. This formula also holds when several $b_i$ vanish.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481, for the affine product up to scaling and
the limit when entries approach infinity. The homogeneous formula in root coordinates is derived
here. -/
public theorem rootHomeomorph_unordered_mk {n : ℕ} (v : Fin n → {w : Fin 2 → ℂ // w ≠ 0}) :
    let p : ℂ[X] := ∏ i, (C ((v i).val 1) * X - C ((v i).val 0))
    let c : Fin (n + 1) → ℂ := fun j ↦ p.coeff j
    ∃ hc : c ≠ 0, rootHomeomorph n (unordered fun i ↦ (OnePoint.homeomorphProjectivization ℂ).symm
      (Projectivization.mk' ℂ (v i))) = Projectivization.mk ℂ c hc :=
  ⟨coeffs_ne (homogeneous_degree v) (homogeneous_ne v), coordinates_rep v⟩

/-- **An inverse coordinate formula retaining roots at infinity.**
Let $p$ be a nonzero complex polynomial of degree $d\le n$. The inverse of the symmetric-product
homeomorphism at the line of its $n+1$ coefficients gives the roots with their multiplicities
and exactly $n-d$ additional points at infinity. No normalization of the leading coefficient is
required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481, for the polynomial bijection with infinity
factors omitted. This multiplicity formula uses the root-sign convention. -/
public theorem rootHomeomorph_symm_coeffs {n : ℕ} (p : ℂ[X]) (hd : p.natDegree ≤ n) (hz : p ≠ 0) :
    ((rootHomeomorph n).symm (Projectivization.mk ℂ (fun i : Fin (n + 1) ↦ p.coeff i)
      (by intro h; exact leadingCoeff_ne_zero.mpr hz
            (congrFun h ⟨p.natDegree, by omega⟩))) : Multiset O) =
        p.roots.map (fun a : ℂ ↦ (a : O)) + Multiset.replicate (n - p.natDegree) ∞ := by
  have h : rootHomeomorph n (rootConfiguration n p hd) = point p hd hz := coordinates_roots p hd hz
  exact congrArg Sym.toMultiset ((rootHomeomorph n).symm_apply_eq.mpr h.symm)

local macro "riemann" : term =>
  `(onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp [Complex.finrank_real_complex]))

/-- **The $n$-fold symmetric product of the unit two-sphere.**
For every $n\ge0$, unordered $n$-tuples on the unit sphere in real three-space form a space
homeomorphic to complex projective $n$-space. Here the sphere has its ordinary metric topology,
and tuples carry the quotient topology from its $n$-fold product.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481, using the Riemann-sphere model there. -/
public def sphereHomeomorph (n : ℕ) : Sym S² n ≃ₜ CP n :=
  (homeomorphCongr (riemann).symm n).trans (rootHomeomorph n)

/-- **Adding infinity commutes with projective stabilization.**
Under the finite symmetric-product homeomorphisms, adding one copy of $\infty$ to an unordered
tuple is exactly the inclusion of its polynomial line in the next coefficient space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481. The stated square is the compatibility
used in passage to the direct limit. -/
public theorem rootHomeomorph_add_infty (n : ℕ) (s : Sym O n) :
    rootHomeomorph (n + 1) (addPoint ∞ n s) =
      Projectivization.CellAttachment.skeletonInclusion (n + 1) (rootHomeomorph n s) := by
  change Projectivization.mk ℂ (coeffs (n + 1) (productPolynomial (∞ ::ₘ s.val)))
      (coeffs_ne ((degree_bound _).trans_eq (Sym.cons ∞ s).prop) (monic_product _).ne_zero) =
    Projectivization.CellAttachment.skeletonInclusion (n + 1) (Projectivization.mk ℂ
      (coeffs n (productPolynomial s.val)) (coeffs_ne ((degree_bound _).trans_eq s.prop)
        (monic_product _).ne_zero))
  rw [Projectivization.CellAttachment.skeletonInclusion_mk]; congr 1
  have h : productPolynomial (∞ ::ₘ s.val) = productPolynomial s.val := by
    unfold productPolynomial finitePart; rw [Multiset.filterMap_cons_none (f := toOpt) ∞ _ rfl]
  rw [h]; funext i; cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]; exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((degree_bound s.val).trans_eq s.prop) (Nat.lt_succ_self _))
  | cast i => rw [Fin.snoc_castSucc]; rfl

open CategoryTheory Limits

/-- **The defining sequence for the infinite symmetric product of the two-sphere.**
Its $n$th space is the unordered $n$-tuples of points of $S^2$; the map to the next stage adds
the pole corresponding to infinity in the Riemann-sphere coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, “Symmetric Products” and Example 4K.4, p. 481. -/
@[expose] public def sphereStages : ℕ ⥤ TopCat.{0} :=
  Functor.ofSequence (X := fun n ↦ TopCat.of (Sym S² n)) fun n ↦
    TopCat.ofHom (addPoint (riemann ∞) n)

/-- **The defining sequence for infinite complex projective space.**
The $n$th space is the space of complex lines in $\mathbb C^{n+1}$ and each transition is the
standard projective hyperplane inclusion, appending a zero in the last coordinate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481, and Example 0.6, pp. 6–7, on the projective
filtration. The maps here are its standard coordinate inclusions. -/
@[expose] public def projectiveStages : ℕ ⥤ TopCat.{0} :=
  Functor.ofSequence (X := fun n ↦ TopCat.of (CP n)) fun n ↦
    TopCat.ofHom (Projectivization.CellAttachment.skeletonInclusion (n + 1))

private def stagesMap : sphereStages ⟶ projectiveStages := NatTrans.ofSequence
  (fun n ↦ (TopCat.isoOfHomeo (sphereHomeomorph n)).hom) (fun n ↦ by
    simp only [sphereStages, projectiveStages, Functor.ofSequence_map_homOfLE_succ]
    apply ConcreteCategory.hom_ext; intro x
    let s : Sym S² n := x
    change rootHomeomorph (n + 1) (Sym.map (riemann).symm (Sym.cons (riemann ∞) s)) =
      Projectivization.CellAttachment.skeletonInclusion (n + 1)
        (rootHomeomorph n (Sym.map (riemann).symm s))
    rw [Sym.map_cons, (riemann).symm_apply_apply]; exact rootHomeomorph_add_infty _ _)

private def stagesIso : sphereStages ≅ projectiveStages := by
  have (n : ℕ) : IsIso (stagesMap.app n) := (TopCat.isoOfHomeo (X := sphereStages.obj n)
    (Y := projectiveStages.obj n) (sphereHomeomorph n)).isIso_hom
  have := NatIso.isIso_of_isIso_app stagesMap
  exact asIso stagesMap

/-- **The infinite symmetric product of the two-sphere is infinite complex projective space.**
Adding the chosen pole to unordered tuples corresponds to including each complex projective stage
in the next. With the direct limit topologies this gives a homeomorphism
$\operatorname{SP}(S^2)\cong\mathbb{CP}^{\infty}$, not merely a weak homotopy equivalence.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481, passing to the direct limit of the finite
homeomorphisms. -/
public def infiniteHomeomorph : ↥(colimit sphereStages) ≃ₜ ↥(colimit projectiveStages) :=
  TopCat.homeoOfIso (colim.mapIso stagesIso)

/-- **The infinite comparison restricts to the finite polynomial homeomorphisms.**
For every $n$, a configuration included from $\operatorname{SP}^n(S^2)$ maps under the direct
limit homeomorphism to the inclusion of its finite coefficient line from $\mathbb{CP}^n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, Example 4K.4, p. 481. The equality on the canonical structure maps
expresses the passage to the direct limit there. -/
public theorem infiniteHomeomorph_ι (n : ℕ) (s : Sym S² n) :
    infiniteHomeomorph (colimit.ι sphereStages n s) =
      colimit.ι projectiveStages n (sphereHomeomorph n s) :=
  ConcreteCategory.congr_hom (colimit.ι_map stagesIso.hom n) s

end AlgebraicTopology.SymmetricSphere

end
