/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Polynomial coordinates on symmetric products of the punctured plane

Use factors $T+a$ as in Hatcher. The constant coefficient is then the product of the
entries with no parity sign. Root counts always include multiplicity. No continuous
ordering of complex roots is used.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.K, immediately following Example 4K.4, pp. 481–482.
-/

public noncomputable section

open Set Function Topology Polynomial
open scoped Polynomial

namespace AlgebraicTopology.SymmetricCircle

abbrev Nonzero := {z : ℂ // z ≠ 0}

/- Keep the multiset carrier and the quotient topology together without introducing
another global or scoped topology instance for symmetric products of arbitrary spaces. -/
@[expose] def Punctured (n : ℕ) : TopCat :=
  let := TopologicalSpace.coinduced (fun a : Fin n → Nonzero => Sym.ofVector (List.Vector.ofFn a))
    inferInstance
  TopCat.of (Sym Nonzero n)

private abbrev tuple {A : Type*} {n : ℕ} (a : Fin n → A) := Sym.ofVector (List.Vector.ofFn a)

private lemma tuple_surj (A : Type*) (n : ℕ) : Surjective (tuple (A := A) (n := n)) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with | _ l =>
    change l.length = n at hs; subst n
    refine ⟨l.get, Sym.ext ?_⟩
    change (↑(List.Vector.toList (List.Vector.ofFn l.get)) : Multiset A) = ↑l
    rw [List.Vector.toList_ofFn, List.ofFn_get]

private lemma tuple_val {A : Type*} {n : ℕ} (a : Fin n → A) :
    (tuple a).val = Finset.univ.val.map a := by
  change (↑(List.Vector.toList (List.Vector.ofFn a)) : Multiset A) = _
  rw [List.Vector.toList_ofFn]; simp

private def factors (s : Multiset ℂ) : ℂ[X] := (s.map fun z => X + C z).prod
private def coeffs {n : ℕ} (a : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (∏ j, (X + C (a j))).coeff i

private lemma factors_tuple {n : ℕ} (a : Fin n → ℂ) :
    factors (tuple a).val = ∏ j, (X + C (a j)) := by
  rw [tuple_val, factors, Multiset.map_map]; rfl

private lemma cont_coeffs (n : ℕ) : Continuous (coeffs (n := n)) := by
  apply continuous_pi; intro i
  have e (a : Fin n → ℂ) := Finset.prod_X_add_C_coeff Finset.univ a (k := i.val) (by simp)
  simpa only [coeffs, e] using! (continuous_finsetSum _ fun t _ =>
    continuous_finsetProd t fun j _ => continuous_apply j :
    Continuous fun a : Fin n → ℂ => ∑ t ∈ Finset.univ.powersetCard (Finset.univ.card - i.val),
      ∏ j ∈ t, a j)

private def make {n : ℕ} (c : Fin n → ℂ) : ℂ[X] := X ^ n + ofFn n c
private lemma monic_make {n : ℕ} (c : Fin n → ℂ) : (make c).Monic :=
  monic_X_pow_add (ofFn_degree_lt c)
private lemma deg_make {n : ℕ} (c : Fin n → ℂ) : (make c).natDegree = n := by
  rw [make, natDegree_add_eq_left_of_degree_lt]; · simp
  · simpa using ofFn_degree_lt c
private lemma make_coeff {n : ℕ} (c : Fin n → ℂ) (i : Fin n) : (make c).coeff i = c i := by
  simp [make, coeff_X_pow, Nat.ne_of_lt i.isLt, i.isLt]

private lemma neg_roots (s : Multiset ℂ) : (factors s).roots = s.map Neg.neg := by
  have e : factors s = ((s.map Neg.neg).map (fun z : ℂ => X - C z)).prod := by
    simp [factors, Multiset.map_map]
  rw [e, roots_multiset_prod_X_sub_C]

private lemma make_coeffs {n : ℕ} (a : Fin n → ℂ) : make (coeffs a) = factors (tuple a).val := by
  let q := factors (tuple a).val
  have mon : q.Monic := by
    rw [show q = ∏ j, (X + C (a j)) from factors_tuple a]
    exact monic_prod_of_monic _ _ fun j _ => monic_X_add_C _
  have deg : q.natDegree = n := by
    rw [show q = ∏ j, (X + C (a j)) from factors_tuple a,
      natDegree_prod _ _ fun j _ => (monic_X_add_C (a j)).ne_zero]; simp
  ext i; rcases lt_trichotomy i n with hi | rfl | hi
  · exact (make_coeff (coeffs a) ⟨i, hi⟩).trans (congrArg (fun p : ℂ[X] => p.coeff i)
      (factors_tuple a).symm)
  · exact (deg_make (coeffs a) ▸ (monic_make (coeffs a)).coeff_natDegree).trans
      (deg ▸ mon.coeff_natDegree).symm
  · rw [coeff_eq_zero_of_natDegree_lt ((deg_make _).trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (deg.trans_lt hi)]

private lemma surj_coeffs (n : ℕ) : Surjective (coeffs (n := n)) := by
  intro c
  let q := make c
  have splits := IsAlgClosed.splits q
  let s : Sym ℂ n := ⟨q.roots.map Neg.neg, by
    rw [Multiset.card_map, splits.natDegree_eq_card_roots.symm, deg_make]⟩
  obtain ⟨a, ha⟩ := tuple_surj ℂ n s
  have eq : factors (tuple a).val = q := by
    rw [ha]; change factors (q.roots.map Neg.neg) = q
    simpa [factors, Multiset.map_map, Function.comp_def, sub_eq_add_neg] using
      (splits.eq_prod_roots_of_monic (monic_make c)).symm
  refine ⟨a, funext fun i => ?_⟩
  exact (congrArg (fun p : ℂ[X] => p.coeff i) ((factors_tuple a).symm.trans eq)).trans
    (make_coeff c i)

private lemma bound {n : ℕ} (a : Fin n → ℂ) (i : Fin n) : ‖a i‖ ≤ ‖coeffs a‖ + 1 := by
  let q := make (coeffs a)
  have root : q.IsRoot (-a i) := by
    apply (mem_roots (monic_make _).ne_zero).mp
    rw [make_coeffs, neg_roots, tuple_val]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have h := root.norm_lt_cauchyBound (monic_make _).ne_zero
  have le : q.cauchyBound ≤ ‖coeffs a‖₊ + 1 := by
    simp only [q, cauchyBound, (monic_make _).leadingCoeff, nnNorm_one, div_one,
      add_le_add_iff_right, deg_make]
    apply Finset.sup_le; intro j hj
    let k : Fin n := ⟨j, Finset.mem_range.mp hj⟩
    change ‖(make (coeffs a)).coeff k‖₊ ≤ _; rw [make_coeff]; exact nnNorm_le_pi_nnNorm _ k
  exact_mod_cast (show ‖a i‖₊ ≤ ‖coeffs a‖₊ + 1 by simpa using h.le.trans le)

private lemma quotient_coeffs (n : ℕ) : IsQuotientMap (coeffs (n := n)) := by
  have proper : IsProperMap (coeffs (n := n)) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨cont_coeffs n, fun {s} hs => ?_⟩
    obtain ⟨b, hb⟩ := hs.isBounded.exists_norm_le
    apply (isCompact_closedBall (0 : Fin n → ℂ) (max b 0 + 1)).of_isClosed_subset
      (hs.isClosed.preimage (cont_coeffs n))
    intro a ha; rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (bound a i).trans (by have := hb _ ha; linarith [le_max_left b 0])
  exact proper.isClosedMap.isQuotientMap (cont_coeffs n) (surj_coeffs n)

abbrev Coeff (n : ℕ) := {c : Fin (n + 1) → ℂ // c 0 ≠ 0}

private lemma const_coeff {n : ℕ} (a : Fin (n + 1) → ℂ) : coeffs a 0 = ∏ i, a i := by
  change (∏ j, (X + C (a j))).coeff 0 = _
  simp [coeff_zero_prod]

private abbrev nzOrder {n : ℕ} (a : Fin n → Nonzero) : Punctured n := tuple a

private lemma quotient_order (n : ℕ) : IsQuotientMap (nzOrder (n := n)) :=
  ⟨⟨rfl⟩, tuple_surj _ _⟩

private def nzTable {n : ℕ} (a : Fin (n + 1) → Nonzero) : Coeff n :=
  ⟨coeffs (fun i => (a i).val), by
    rw [const_coeff]; exact Finset.prod_ne_zero_iff.mpr fun i _ => (a i).2⟩

private def domain (n : ℕ) : (Fin (n + 1) → Nonzero) ≃ₜ
    (coeffs (n := n + 1) ⁻¹' {c | c 0 ≠ 0}) where
  toFun a := ⟨fun i => (a i).val, (nzTable a).2⟩
  invFun z i := ⟨z.val i, by
    have h : coeffs z.val 0 ≠ 0 := z.2
    rw [const_coeff, Finset.prod_ne_zero_iff] at h; exact h i (Finset.mem_univ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  continuous_invFun := continuous_pi fun i =>
     ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

private lemma quotient_table (n : ℕ) : IsQuotientMap (nzTable (n := n)) := by
  let U : Set (Fin (n + 1) → ℂ) := {c | c 0 ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (continuous_apply (0 : Fin (n + 1))) continuous_const
  have hq := (quotient_coeffs (n + 1)).restrictPreimage_isOpen ho
  have hd : IsQuotientMap (domain n) := (domain n).isQuotientMap
  have eq : U.restrictPreimage (coeffs (n := n + 1)) ∘ domain n = nzTable := by
    funext a; apply Subtype.ext; rfl
  exact eq ▸ hq.comp hd

/- Sign convention: the polynomial associated with the multiset has the negatives
of its entries as roots. -/
def polynomial {n : ℕ} (s : Punctured n) : ℂ[X] := factors (s.val.map Subtype.val)

private lemma poly_order {n : ℕ} (a : Fin n → Nonzero) :
    polynomial (nzOrder a) = ∏ i, (X + C (a i).val) := by
  change factors ((tuple a).val.map Subtype.val) = _
  rw [tuple_val, Multiset.map_map, ← tuple_val]; exact factors_tuple _

private def table {n : ℕ} (s : Punctured (n + 1)) : Coeff n :=
  ⟨fun i => (polynomial s).coeff i, by
    obtain ⟨a, rfl⟩ := (quotient_order (n + 1)).surjective s
    change (polynomial (nzOrder a)).coeff 0 ≠ 0
    rw [poly_order]; exact (nzTable a).2⟩

private lemma table_order {n : ℕ} (a : Fin (n + 1) → Nonzero) : table (nzOrder a) = nzTable a :=
  Subtype.ext (funext fun i => congrArg (fun q : ℂ[X] => q.coeff i) (poly_order a))

private lemma quotient_unordered_table (n : ℕ) : IsQuotientMap (table (n := n)) := by
  apply (quotient_order (n + 1)).of_comp_isQuotientMap
  rw [show table ∘ nzOrder = nzTable (n := n) from funext table_order]; exact quotient_table n

private lemma table_inj (n : ℕ) : Injective (table (n := n)) := by
  intro s t e
  obtain ⟨a, rfl⟩ := (quotient_order (n + 1)).surjective s
  obtain ⟨b, rfl⟩ := (quotient_order (n + 1)).surjective t
  rw [table_order, table_order] at e
  have h := congrArg make (congrArg Subtype.val e)
  change make (coeffs (fun i => (a i).val)) = make (coeffs (fun i => (b i).val)) at h
  rw [make_coeffs, make_coeffs] at h
  have hr := congrArg Polynomial.roots h
  rw [neg_roots, neg_roots] at hr
  have v := Multiset.map_injective (neg_injective (G := ℂ)) hr
  apply Sym.ext; apply Multiset.map_injective (Subtype.val_injective (p := (· ≠ (0 : ℂ))))
  change (tuple a).val.map Subtype.val = (tuple b).val.map Subtype.val
  simp only [tuple_val, Multiset.map_map, Function.comp_def] at v ⊢
  exact v

/-- **Symmetric products of the punctured plane have monic polynomial coordinates.**
For a positive integer $d$, unordered $d$-tuples of nonzero complex numbers, with the
permutation quotient topology, are homeomorphic to the lower coefficients of monic
degree-$d$ polynomials with nonzero constant term. Each entry $a$ contributes $T+a$;
repetitions give repeated factors, not fewer entries.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, following Example 4K.4, pp. 481–482. -/
def polynomialCoordinates (n : ℕ) : Punctured (n + 1) ≃ₜ Coeff n := by
  let e := Equiv.ofBijective table ⟨table_inj n, (quotient_unordered_table n).surjective⟩
  exact ⟨e, (quotient_unordered_table n).continuous,
    (quotient_unordered_table n).continuous_iff.mpr (by
      change Continuous (e.symm ∘ e)
      simpa using (continuous_id : Continuous (id : Punctured (n + 1) → _)))⟩

theorem coordinates_coeff {n : ℕ} (s : Punctured (n + 1)) (i : Fin (n + 1)) :
    (polynomialCoordinates n s).val i = (polynomial s).coeff i := by rfl

theorem coordinates_zero {n : ℕ} (s : Punctured (n + 1)) :
    (polynomialCoordinates n s).val 0 = (s.val.map Subtype.val).prod := by
  obtain ⟨a, rfl⟩ := (quotient_order (n + 1)).surjective s
  rw [coordinates_coeff, poly_order]
  change (∏ i, (X + C (a i).val)).coeff 0 = ((tuple a).val.map Subtype.val).prod
  rw [tuple_val, Multiset.map_map]; exact const_coeff _

theorem coordinates_tuple {n : ℕ} (a : Fin (n + 1) → Nonzero) (i : Fin (n + 1)) :
    (polynomialCoordinates n (Sym.ofVector (List.Vector.ofFn a))).val i =
      (∏ j, (X + C (a j).val)).coeff i := by
  exact congrFun (congrArg Subtype.val (table_order a)) i

/-- **Inverse polynomial coordinates recover the negative roots with multiplicities.**
For a monic positive-degree polynomial with nonzero constant coefficient, the associated
unordered tuple in the punctured plane consists of its roots with their signs reversed.
Every root occurs as many times as its multiplicity.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.K, following Example 4K.4, pp. 481–482, with factors $T+a$. -/
theorem roots_inverse {n : ℕ} (c : Coeff n) :
    ((X : ℂ[X]) ^ (n + 1) + ofFn (n + 1) c.val).roots =
      ((polynomialCoordinates n).symm c).val.map (fun z : Nonzero => -z.val) := by
  obtain ⟨s, rfl⟩ := (polynomialCoordinates n).surjective c
  rw [Homeomorph.symm_apply_apply]; obtain ⟨a, rfl⟩ := (quotient_order _).surjective s
  change (make (table (nzOrder a)).val).roots = (tuple a).val.map _
  rw [table_order]; change (make (coeffs (fun i => (a i).val))).roots = _
  rw [make_coeffs, neg_roots]; simp only [tuple_val, Multiset.map_map, Function.comp_def]

end AlgebraicTopology.SymmetricCircle
