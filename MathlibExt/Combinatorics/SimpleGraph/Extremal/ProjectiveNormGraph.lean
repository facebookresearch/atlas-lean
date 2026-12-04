/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Projective norm graphs

The projective norm graph on `L × Kˣ` joins distinct vertices when the norm of the sum of
their first coordinates equals the product of their second coordinates.

For fields of sizes `q` and `q³` with `q = p^k` and prime `p ≠ 2, 3`, the number of
complete-between pairs of four and six vertices is at least
`(q³ - 1)(q - 1)(q³ - 24)`. The proof constructs one configuration using the cubic Frobenius
and then counts distinct images under scaled translations, excluding translations that
identify vertices across the parts.

The count is promoted from this repository's FormalizedPapers formalization of
Bayer, Mészáros, Rónyai and Szabó, *Exploring Projective Norm Graphs* (arXiv:1908.05190v1),
Theorem 2.
-/

namespace SimpleGraph

open scoped BigOperators Polynomial

/-- The loopless projective norm graph with vertex type `L × Kˣ`. Two distinct vertices are
adjacent when the `L/K` norm of the sum of their first coordinates is the product of
their second coordinates. -/
@[expose] public def projectiveNormGraph (K L : Type*) [Field K] [Field L] [Algebra K L] :
    SimpleGraph (L × Kˣ) where
  Adj u v := u ≠ v ∧ Algebra.norm K (u.1 + v.1) = (u.2 : K) * (v.2 : K)
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa only [add_comm, mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency is the norm equation together with distinctness of the two vertices. -/
public theorem projectiveNormGraph_adj {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u v : L × Kˣ} :
    (projectiveNormGraph K L).Adj u v ↔
      u ≠ v ∧ Algebra.norm K (u.1 + v.1) = (u.2 : K) * (v.2 : K) :=
  Iff.rfl

private def NormBicliques (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  {st : Finset (L × Kˣ) × Finset (L × Kˣ) //
    st.1.card = 4 ∧ st.2.card = 6 ∧ Disjoint st.1 st.2 ∧
      ∀ u ∈ st.1, ∀ v ∈ st.2,
        Algebra.norm K (u.1 + v.1) = (u.2 : K) * (v.2 : K)}

private def cubicProduct {E : Type*} [Field E] (f : E →+* E) (x : E) : E :=
  x * f x * f (f x)

private lemma cubicProduct_mul {E : Type*} [Field E] (f : E →+* E) (x y : E) :
    cubicProduct f (x * y) = cubicProduct f x * cubicProduct f y := by
  simp only [cubicProduct, map_mul]
  ring

private lemma branch_left {E : Type*} [Field E] (f : E →+* E) (x : E)
    (hx : f x * (x + 1) + 1 = 0) :
    x ≠ 0 ∧ x + 1 ≠ 0 ∧ f (f (f x)) = x ∧
      cubicProduct f x = 1 ∧ cubicProduct f (x + 1) = -1 := by
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : x + 1 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_add] at hx
    exact one_ne_zero hx
  have hf : f x = -1 / (x + 1) := by
    apply (eq_div_iff h1).2
    linear_combination hx
  have hff : f (f x) = -(x + 1) / x := by
    rw [hf, map_div₀, map_neg, map_one, map_add, map_one, hf]
    field_simp [h0, h1]
    ring
  have hfff : f (f (f x)) = x := by
    rw [hff, map_div₀, map_neg, map_add, map_one, hf]
    field_simp [h0, h1]
    ring
  refine ⟨h0, h1, hfff, ?_, ?_⟩
  · rw [cubicProduct, hff, hf]
    field_simp [h0, h1]
  · simp only [cubicProduct, map_add, map_one]
    rw [hff, hf]
    field_simp [h0, h1]
    ring

private lemma branch_right {E : Type*} [Field E] (f : E →+* E) (x : E)
    (hx : x * f x + x + 1 = 0) :
    x ≠ 0 ∧ x + 1 ≠ 0 ∧ f (f (f x)) = x ∧
      cubicProduct f x = 1 ∧ cubicProduct f (x + 1) = -1 := by
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : x + 1 ≠ 0 := by
    intro h
    have he : x = -1 := by linear_combination h
    rw [he, map_neg, map_one] at hx
    norm_num at hx
  have hf : f x = -(x + 1) / x := by
    apply (eq_div_iff h0).2
    linear_combination hx
  have hff : f (f x) = -1 / (x + 1) := by
    rw [hf, map_div₀, map_neg, map_add, map_one, hf]
    field_simp [h0, h1]
    ring
  have hfff : f (f (f x)) = x := by
    rw [hff, map_div₀, map_neg, map_one, map_add, map_one, hf]
    field_simp [h0, h1]
    ring
  refine ⟨h0, h1, hfff, ?_, ?_⟩
  · rw [cubicProduct, hff, hf]
    field_simp [h0, h1]
  · simp only [cubicProduct, map_add, map_one]
    rw [hff, hf]
    field_simp [h0, h1]
    ring

private lemma doubling_seed {E : Type*} [Field E] (f : E →+* E)
    (h2 : (2 : E) ≠ 0) (z : E)
    (hz : f z * (z + 1) + 1 = 0) (hn : f z ≠ z) :
    ∃ a r : E, a * f a + a + 1 = 0 ∧ f a ≠ a ∧
      r ^ 2 = a ^ 2 + a + 1 ∧ a ^ 2 + a + 1 ≠ 0 ∧ f r * a = r := by
  have hb := branch_left f z hz
  have hz0 := hb.1
  have hz1 := hb.2.1
  have hq : z ^ 2 + z + 1 ≠ 0 := by
    intro h
    apply hn
    apply (mul_right_cancel₀ hz1)
    linear_combination hz - h
  have hd : 2 * z + 1 ≠ 0 := by
    intro h
    have hh := congrArg f h
    simp only [map_add, map_mul, map_ofNat, map_one, map_zero] at hh
    apply hn
    apply (mul_left_cancel₀ h2)
    linear_combination hh - h
  have hzm : z - 1 ≠ 0 := by
    intro h
    have he : z = 1 := sub_eq_zero.mp h
    exact hn (by rw [he, map_one])
  have hzz : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
    exact mul_ne_zero hzm hz1
  have hd' := hd
  have hdm : z * 2 + 1 ≠ 0 := by simpa [mul_comm] using hd
  have hzm' := hzm
  have hdd : (2 * z + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hdz : (z - 1) * (2 * z + 1) ≠ 0 := mul_ne_zero hzm hd
  ring_nf at hd' hzm' hdd hdz
  have hf : f z = -1 / (z + 1) := by
    apply (eq_div_iff hz1).2
    linear_combination hz
  let a := (z ^ 2 - 1) / (2 * z + 1)
  let r := (z ^ 2 + z + 1) / (2 * z + 1)
  have hr0 : r ≠ 0 := div_ne_zero hq hd
  have hrsq : r ^ 2 = a ^ 2 + a + 1 := by
    dsimp [a, r]
    field_simp [hd, hd', hdm, hdd]
    ring
  have ha : a * f a + a + 1 = 0 := by
    dsimp [a]
    simp only [map_div₀, map_sub, map_pow, map_one, map_add, map_mul, map_ofNat, hf]
    field_simp [hz1, hzm, hd, hd', hdm, hzm', hdd, hdz]
    ring_nf
    field_simp [hzm']
    ring
  refine ⟨a, r, ha, ?_, hrsq, ?_, ?_⟩
  · intro he
    have : a ^ 2 + a + 1 = 0 := by
      rw [he] at ha
      simpa [pow_two] using ha
    exact pow_ne_zero 2 hr0 (hrsq.trans this)
  · rw [← hrsq]
    exact pow_ne_zero _ hr0
  · dsimp [a, r]
    simp only [map_div₀, map_add, map_pow, map_one, map_mul, map_ofNat, hf]
    field_simp [hz1, hzm, hd, hd', hdm, hzm', hdd, hdz]
    ring_nf
    field_simp [hzm']
    ring

private lemma finiteField_range {L E : Type*} [Field L] [Fintype L] [Field E]
    [Algebra L E] (x : E) (hx : x ^ Fintype.card L = x) :
    ∃ y : L, algebraMap L E y = x := by
  have hs : (Polynomial.X ^ Fintype.card L - Polynomial.X : L[X]).Splits := by
    simpa only [Nat.card_eq_fintype_card] using
      (Polynomial.splits_X_pow_nat_card_sub_X (K := L))
  exact hs.mem_range_of_isRoot
    (Polynomial.X_pow_sub_X_ne_zero (R := L) Fintype.one_lt_card)
    (by simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero] using hx)

private lemma frob_cube {E : Type*} [Field E] (p k : ℕ) [Fact p.Prime] [CharP E p]
    (x : E) :
    iterateFrobenius E p k (iterateFrobenius E p k (iterateFrobenius E p k x)) =
      x ^ ((p ^ k) ^ 3) := by
  simp only [iterateFrobenius_def, ← pow_mul]
  congr 1
  ring

private lemma exists_nonfixed_branch (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (L : Type*) [Field L] [Fintype L] [CharP L p]
    (hcard : Fintype.card L = (p ^ k) ^ 3) :
    ∃ z : L, iterateFrobenius L p k z * (z + 1) + 1 = 0 ∧
      iterateFrobenius L p k z ≠ z := by
  classical
  let q := p ^ k
  have hq : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hk) (Fact.out : p.Prime).one_lt
  have hq0 : (q : L) = 0 := by
    rw [CharP.cast_eq_zero_iff L p]
    exact dvd_pow_self p (Nat.ne_of_gt hk)
  let P : L[X] := Polynomial.X ^ q * (Polynomial.X + 1) + 1
  have hdeg : P.natDegree = q + 1 := by
    simp only [P, Polynomial.natDegree_add_one]
    rw [Polynomial.natDegree_mul (by simp [Polynomial.X_ne_zero])
      (by simpa using (Polynomial.X_add_C_ne_zero (1 : L)))]
    simp
  have hder : P.derivative = Polynomial.X ^ q := by
    simp [P, Polynomial.derivative_mul, Polynomial.derivative_pow, hq0]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def', hder]
    refine ⟨1, -(Polynomial.X + 1), ?_⟩
    dsimp [P]
    ring
  let E := AlgebraicClosure L
  let : CharP E p := charP_of_injective_algebraMap' L p
  have hsplit : P.Splits := by
    apply (IsAlgClosed.splits (P.map (algebraMap L E))).of_splits_map (algebraMap L E)
    intro x hx
    have he : iterateFrobenius E p k x * (x + 1) + 1 = 0 := by
      simpa [P, Polynomial.IsRoot.def, iterateFrobenius_def, q] using
        (Polynomial.isRoot_of_mem_roots hx)
    have hfix := (branch_left (iterateFrobenius E p k) x he).2.2.1
    rw [frob_cube] at hfix
    exact finiteField_range x (hcard ▸ hfix)
  let S := P.roots.toFinset
  have hS : S.card = q + 1 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← hsplit.natDegree_eq_card_roots, hdeg]
  have hmem : ∀ x ∈ S, iterateFrobenius L p k x * (x + 1) + 1 = 0 := by
    intro x hx
    simpa [P, Polynomial.IsRoot.def, iterateFrobenius_def, q] using
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  by_contra h
  have hall : ∀ x ∈ S, iterateFrobenius L p k x = x := by
    intro x hx
    by_contra hn
    exact h ⟨x, hmem x hx, hn⟩
  let Q : L[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hQdeg : Q.natDegree = 2 := by
    dsimp [Q]
    rw [Polynomial.natDegree_add_one,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hQ0 : Q ≠ 0 := by
    intro hh
    rw [hh, Polynomial.natDegree_zero] at hQdeg
    contradiction
  have hsub : S ⊆ Q.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hQ0).2
    have he := hmem x hx
    rw [hall x hx] at he
    simpa [Q, Polynomial.IsRoot.def, pow_two, mul_add, add_assoc] using he
  have hc := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))
  rw [hS, hQdeg] at hc
  omega

private def branchForm {E : Type*} [Field E] (f : E →+* E) (x a : E) : E :=
  x * f x + f x * a + a * f a

private lemma norms_of_pair {E : Type*} [Field E] (f : E →+* E) (a y : E)
    (ha : cubicProduct f a = 1)
    (hy : branchForm f y 1 = 0 ∨ branchForm f 1 y = 0)
    (hya : branchForm f y a = 0 ∨ branchForm f a y = 0) :
    cubicProduct f y = 1 ∧ cubicProduct f (y + 1) = -1 ∧
      cubicProduct f (y + a) = -1 := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, cubicProduct] at ha
  have hfa0 : f a ≠ 0 := (map_ne_zero f).2 ha0
  have hy' : cubicProduct f y = 1 ∧ cubicProduct f (y + 1) = -1 := by
    rcases hy with h | h
    · exact (branch_left f y (by simpa [branchForm, mul_add, add_mul, mul_comm] using h)).2.2.2
    · exact (branch_right f y (by
        simpa [branchForm, add_comm, add_left_comm, add_assoc] using h)).2.2.2
  have hya' : cubicProduct f (y / a + 1) = -1 := by
    rcases hya with h | h
    · apply (branch_left f (y / a) ?_).2.2.2.2
      simp only [map_div₀]
      apply (mul_left_cancel₀ (mul_ne_zero ha0 hfa0))
      dsimp [branchForm] at h
      field_simp [ha0, hfa0]
      linear_combination h
    · apply (branch_right f (y / a) ?_).2.2.2.2
      simp only [map_div₀]
      apply (mul_left_cancel₀ (mul_ne_zero ha0 hfa0))
      dsimp [branchForm] at h
      field_simp [ha0, hfa0]
      linear_combination h
  refine ⟨hy'.1, hy'.2, ?_⟩
  rw [show y + a = a * (y / a + 1) by field_simp [ha0], cubicProduct_mul, ha, hya']
  simp

private lemma six_solutions {E : Type*} [Field E] (f : E →+* E)
    (h2 : (2 : E) ≠ 0) (h3 : (3 : E) ≠ 0) (a r : E)
    (ha : a * f a + a + 1 = 0) (hna : f a ≠ a)
    (hr : r ^ 2 = a ^ 2 + a + 1) (hd : a ^ 2 + a + 1 ≠ 0)
    (hfr : f r * a = r) :
    ∃ S : Finset E, S.card = 6 ∧ ∀ y ∈ S,
      cubicProduct f y = 1 ∧ cubicProduct f (y + 1) = -1 ∧
        cubicProduct f (y + a) = -1 := by
  classical
  have hab := branch_right f a ha
  have ha0 := hab.1
  have ha1 := hab.2.1
  have hfa : f a = -(a + 1) / a := by
    apply (eq_div_iff ha0).2
    linear_combination ha
  have hfra : f r = r / a := (eq_div_iff ha0).2 hfr
  have ha2 : a + 2 ≠ 0 := by
    intro h
    have he : a = -2 := by linear_combination h
    exact hna (by rw [he, map_neg, map_ofNat])
  have ham : a - 1 ≠ 0 := by
    intro h
    have he : a = 1 := sub_eq_zero.mp h
    exact hna (by rw [he, map_one])
  have ha21 : 2 * a + 1 ≠ 0 := by
    intro h
    have hh := congrArg f h
    simp only [map_add, map_mul, map_ofNat, map_one, map_zero] at hh
    apply hna
    apply (mul_left_cancel₀ h2)
    linear_combination hh - h
  have ha21' : a * 2 + 1 ≠ 0 := by simpa [mul_comm] using ha21
  have ham' : -1 + a ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using ham
  have ha2' : -2 - a ≠ 0 := by
    rw [show -2 - a = -(a + 2) by ring]
    exact neg_ne_zero.mpr ha2
  have hr0 : r ≠ 0 := by
    intro h
    apply hd
    simpa [h] using hr.symm
  let u := -(2 * a + 1) / (a + 2)
  let v := -a * (a + 2) / (2 * a + 1)
  let w := -a / (a + 1)
  let x := -(a + 1)
  let s := -(a + 1) + r
  let t := -(a + 1) - r
  have hfu : f u = (a + 2) / (a - 1) := by
    dsimp [u]
    simp only [map_div₀, map_neg, map_add, map_mul, map_ofNat, map_one, hfa]
    field_simp [ha0, ham, ham']
    ring_nf
    field_simp [ham']
    ring
  have hfv : f v = -(a + 1) * (a - 1) / (a * (a + 2)) := by
    dsimp [v]
    simp only [map_div₀, map_neg, map_add, map_mul, map_ofNat, map_one, hfa]
    field_simp [ha0, ha2]
    ring_nf
    field_simp [ha2']
    ring
  have hfw : f w = -(a + 1) := by
    dsimp [w]
    simp only [map_div₀, map_neg, map_add, map_one, hfa]
    field_simp [ha0]
    ring
  have hfx : f x = 1 / a := by
    dsimp [x]
    simp only [map_neg, map_add, map_one, hfa]
    field_simp [ha0]
    ring
  have hfs : f s = (1 + r) / a := by
    dsimp [s]
    simp only [map_neg, map_add, map_one, hfa, hfra]
    field_simp [ha0]
    ring
  have hft : f t = (1 - r) / a := by
    dsimp [t]
    simp only [map_neg, map_sub, map_add, map_one, hfa, hfra]
    field_simp [ha0]
    ring
  have hu : branchForm f u 1 = 0 ∧ branchForm f u a = 0 := by
    dsimp [branchForm]
    rw [map_one, hfu, hfa]
    dsimp [u]
    constructor <;> field_simp [ha0, ha2, ham] <;> ring
  have hv : branchForm f 1 v = 0 ∧ branchForm f a v = 0 := by
    dsimp [branchForm]
    rw [map_one, hfv, hfa]
    dsimp [v]
    constructor <;> field_simp [ha0, ha2, ha21, ha21'] <;> ring
  have hw : branchForm f w 1 = 0 ∧ branchForm f a w = 0 := by
    dsimp [branchForm]
    rw [map_one, hfw, hfa]
    dsimp [w]
    constructor <;> field_simp [ha0, ha1] <;> ring
  have hx : branchForm f x 1 = 0 ∧ branchForm f a x = 0 := by
    dsimp [branchForm]
    rw [map_one, hfx, hfa]
    dsimp [x]
    constructor <;> field_simp [ha0] <;> ring
  have hs : branchForm f 1 s = 0 ∧ branchForm f s a = 0 := by
    dsimp [branchForm]
    rw [map_one, hfs, hfa]
    dsimp [s]
    constructor <;> field_simp [ha0] <;> linear_combination hr
  have ht : branchForm f 1 t = 0 ∧ branchForm f t a = 0 := by
    dsimp [branchForm]
    rw [map_one, hft, hfa]
    dsimp [t]
    constructor <;> field_simp [ha0] <;> linear_combination hr
  have huv : u ≠ v := by
    intro he
    have he' : (a - 1) * (a ^ 2 + a + 1) = 0 := by
      dsimp [u, v] at he
      field_simp [ha2, ha21, ha21'] at he
      linear_combination he
    exact mul_ne_zero ham hd he'
  have huw : u ≠ w := by
    intro he
    apply hd
    dsimp [u, w] at he
    field_simp [ha2, ha1] at he
    linear_combination -he
  have hux : u ≠ x := by
    intro he
    apply hd
    dsimp [u, x] at he
    field_simp [ha2] at he
    linear_combination he
  have hvw : v ≠ w := by
    intro he
    apply hd
    dsimp [v, w] at he
    field_simp [ha21, ha21', ha1] at he
    linear_combination -he
  have hvx : v ≠ x := by
    intro he
    apply hd
    dsimp [v, x] at he
    field_simp [ha21, ha21'] at he
    linear_combination he
  have hwx : w ≠ x := by
    intro he
    apply hd
    dsimp [w, x] at he
    field_simp [ha1] at he
    linear_combination he
  let Q : E → E := fun y => y ^ 2 + 2 * (a + 1) * y + a
  have hQu : Q u ≠ 0 := by
    intro he
    have he' : 3 * (a + 1) * (a ^ 2 + a + 1) = 0 := by
      dsimp [Q, u] at he
      field_simp [ha2] at he
      linear_combination -he
    exact mul_ne_zero (mul_ne_zero h3 ha1) hd he'
  have hQv : Q v ≠ 0 := by
    intro he
    have he' : 3 * a * (a + 1) * (a ^ 2 + a + 1) = 0 := by
      dsimp [Q, v] at he
      field_simp [ha21, ha21'] at he
      linear_combination -he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 ha0) ha1) hd he'
  have hQw : Q w ≠ 0 := by
    intro he
    have he' : a * (a ^ 2 + a + 1) = 0 := by
      dsimp [Q, w] at he
      field_simp [ha1] at he
      linear_combination -he
    exact mul_ne_zero ha0 hd he'
  have hQx : Q x ≠ 0 := by
    intro he
    apply hd
    dsimp [Q, x] at he
    linear_combination -he
  have hQs : Q s = 0 := by dsimp [Q, s]; linear_combination hr
  have hQt : Q t = 0 := by dsimp [Q, t]; linear_combination hr
  have hst : s ≠ t := by
    intro he
    have : 2 * r = 0 := by dsimp [s, t] at he; linear_combination he
    exact mul_ne_zero h2 hr0 this
  let U : Finset E := {u, v, w, x}
  let V : Finset E := {s, t}
  have hU : U.card = 4 := by
    simp [U, huv, huw, hux, hvw, hvx, hwx]
  have hV : V.card = 2 := by simp [V, hst]
  have hUV : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have hny : Q y ≠ 0 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hQu
      · exact hQv
      · exact hQw
      · exact hQx
    have hzy : Q y = 0 := by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hQs
      · exact hQt
    exact hny hzy
  refine ⟨U ∪ V, by rw [Finset.card_union_of_disjoint hUV, hU, hV], ?_⟩
  intro y hy
  apply norms_of_pair f a y hab.2.2.2.1
  all_goals
    simp only [Finset.mem_union, U, V, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with (rfl | rfl | rfl | rfl) | (rfl | rfl)
  · exact Or.inl hu.1
  · exact Or.inr hv.1
  · exact Or.inl hw.1
  · exact Or.inl hx.1
  · exact Or.inr hs.1
  · exact Or.inr ht.1
  · exact Or.inl hu.2
  · exact Or.inr hv.2
  · exact Or.inr hw.2
  · exact Or.inr hx.2
  · exact Or.inl hs.2
  · exact Or.inl ht.2

private lemma norm_as_cubic (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L p] (hK : Fintype.card K = p ^ k)
    (hL : Fintype.card L = (p ^ k) ^ 3) (x : L) :
    algebraMap K L (Algebra.norm K x) = cubicProduct (iterateFrobenius L p k) x := by
  let q := p ^ k
  have hq : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hk) (Fact.out : p.Prime).one_lt
  have hq1 : 1 ≤ q := hq.le
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq1
  have hsub : (q - 1) + 1 = q := Nat.sub_add_cancel hq1
  have hsub3 : (q ^ 3 - 1) + 1 = q ^ 3 := Nat.sub_add_cancel hq3
  have hexp : (q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1 := by
    have he : q ^ 3 - 1 = (q ^ 2 + q + 1) * (q - 1) := by
      nlinarith [hsub]
    rw [he, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq)]
  rw [FiniteField.algebraMap_norm_eq_pow, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, hK, hL, hexp]
  simp only [cubicProduct, iterateFrobenius_def, ← pow_mul]
  rw [show q ^ 2 + q + 1 = 1 + q + q * q by ring, pow_add, pow_add, pow_one]

private lemma field_small_nonzero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (E : Type*) [Field E] [CharP E p] : (2 : E) ≠ 0 ∧ (3 : E) ≠ 0 := by
  have hp : 5 ≤ p := (Fact.out : p.Prime).five_le_of_ne_two_of_ne_three hp2 hp3
  constructor
  · change ¬((2 : ℕ) : E) = 0
    rw [CharP.cast_eq_zero_iff E p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · change ¬((3 : ℕ) : E) = 0
    rw [CharP.cast_eq_zero_iff E p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

open scoped Classical in
private lemma seed_vertices (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L p] (hK : Fintype.card K = p ^ k)
    (hL : Fintype.card L = (p ^ k) ^ 3) :
    ∃ b : L, ∃ U V : Finset (L × Kˣ),
      iterateFrobenius L p k b ≠ b ∧
      U.image Prod.fst = {0, 1, (2 : L)⁻¹, b} ∧ U.card = 4 ∧ V.card = 6 ∧
      ∀ u ∈ U, ∀ v ∈ V, Algebra.norm K (u.1 + v.1) = (u.2 : K) * (v.2 : K) := by
  classical
  let : Module.Finite K L := Module.Finite.of_finite
  let f := iterateFrobenius L p k
  obtain ⟨h2, h3⟩ := field_small_nonzero p hp2 hp3 L
  obtain ⟨z, hz, hnz⟩ := exists_nonfixed_branch p k hk L hL
  obtain ⟨a, r, ha, hna, hr, hd, hfr⟩ := doubling_seed f h2 z hz hnz
  obtain ⟨S, hS, hsol⟩ := six_solutions f h2 h3 a r ha hna hr hd hfr
  have hnorm := norm_as_cubic p k hk K L hK hL
  have hab := branch_right f a ha
  have ha0 := hab.1
  have ha1 := hab.2.1
  have hNa : Algebra.norm K a = 1 := by
    apply (algebraMap K L).injective
    rw [hnorm, map_one]
    exact hab.2.2.2.1
  have hNa1 : Algebra.norm K (a + 1) = -1 := by
    apply (algebraMap K L).injective
    rw [hnorm, map_neg, map_one]
    exact hab.2.2.2.2
  have hN2 : algebraMap K L (Algebra.norm K (2 : L)) = 8 := by
    rw [hnorm]
    simp only [cubicProduct, map_ofNat]
    norm_num
  let b := (a + 1)⁻¹
  have hb0 : b ≠ 0 := inv_ne_zero ha1
  have hnb : f b ≠ b := by
    intro he
    apply hna
    dsimp [b] at he
    rw [map_inv₀, map_add, map_one] at he
    exact add_right_cancel (inv_injective he)
  have hb1 : b ≠ 1 := by
    intro he
    exact hnb (by rw [he, map_one])
  have hbh : b ≠ (2 : L)⁻¹ := by
    intro he
    exact hnb (by rw [he, map_inv₀, map_ofNat])
  have hh0 : (2 : L)⁻¹ ≠ 0 := inv_ne_zero h2
  have hh1 : (2 : L)⁻¹ ≠ 1 := by
    intro he
    have he' : (2 : L) = 1 := inv_eq_one.mp he
    have : (1 : L) = 0 := by linear_combination he'
    exact one_ne_zero this
  have hNb : Algebra.norm K b = -1 := by
    dsimp [b]
    rw [Algebra.norm_inv, hNa1]
    simp
  let d : Kˣ := -Units.mk0 (Algebra.norm K ((2 : L)⁻¹))
    (Algebra.norm_ne_zero_iff.mpr hh0)
  let U : Finset (L × Kˣ) := {(0, 1), (1, 1), ((2 : L)⁻¹, d), (b, 1)}
  have hU : U.card = 4 := by
    simp [U, Prod.mk.injEq, hb0.symm, hb1.symm, hh0.symm, hh1.symm, hbh.symm]
  have hUf : U.image Prod.fst = {0, 1, (2 : L)⁻¹, b} := by simp [U]
  have hy1 : ∀ y ∈ S, y ≠ 1 := by
    intro y hy he
    have hh := (hsol y hy).2.1
    rw [he] at hh
    have he2 : (1 : L) + 1 = 2 := by ring
    rw [he2] at hh
    simp only [cubicProduct, map_ofNat] at hh
    have : (3 : L) * 3 = 0 := by linear_combination hh
    exact mul_ne_zero h3 h3 this
  let W : S → L × Kˣ := fun y =>
    ((y.val - 1)⁻¹, Units.mk0 (Algebra.norm K ((y.val - 1)⁻¹))
      (Algebra.norm_ne_zero_iff.mpr (inv_ne_zero (sub_ne_zero.mpr (hy1 y.val y.property)))))
  have hWi : Function.Injective W := by
    intro x y h
    apply Subtype.ext
    have hh := congrArg Prod.fst h
    exact sub_left_injective (inv_injective hh)
  let V := Finset.univ.image W
  have hV : V.card = 6 := by
    rw [Finset.card_image_of_injective _ hWi, Finset.card_univ, Fintype.card_coe, hS]
  refine ⟨b, U, V, hnb, hUf, hU, hV, ?_⟩
  intro u hu v hv
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
  have hy := hsol y.val y.property
  have hy0 : y.val - 1 ≠ 0 := sub_ne_zero.mpr (hy1 _ y.property)
  have hNy : Algebra.norm K y.val = 1 := by
    apply (algebraMap K L).injective
    rw [hnorm, map_one]
    exact hy.1
  have hNy1 : Algebra.norm K (y.val + 1) = -1 := by
    apply (algebraMap K L).injective
    rw [hnorm, map_neg, map_one]
    exact hy.2.1
  have hNya : Algebra.norm K (y.val + a) = -1 := by
    apply (algebraMap K L).injective
    rw [hnorm, map_neg, map_one]
    exact hy.2.2
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · simp [W]
  · change Algebra.norm K (1 + (y.val - 1)⁻¹) = 1 * Algebra.norm K ((y.val - 1)⁻¹)
    rw [show 1 + (y.val - 1)⁻¹ = (y.val - 1)⁻¹ * y.val by field_simp [hy0]; ring,
      map_mul, hNy]
    ring
  · change Algebra.norm K ((2 : L)⁻¹ + (y.val - 1)⁻¹) =
      -Algebra.norm K ((2 : L)⁻¹) * Algebra.norm K ((y.val - 1)⁻¹)
    rw [show (2 : L)⁻¹ + (y.val - 1)⁻¹ =
      (2 : L)⁻¹ * (y.val - 1)⁻¹ * (y.val + 1) by field_simp [h2, hy0]; ring,
      map_mul, map_mul, hNy1]
    ring
  · change Algebra.norm K (b + (y.val - 1)⁻¹) = 1 * Algebra.norm K ((y.val - 1)⁻¹)
    rw [show b + (y.val - 1)⁻¹ = b * (y.val - 1)⁻¹ * (y.val + a) by
      dsimp [b]; field_simp [ha1, hy0]; ring,
      map_mul, map_mul, hNb, hNya]
    ring

private lemma affine_two_fixed {E : Type*} [Field E] (f : E →+* E)
    (α β x y : E) (hxy : x ≠ y) (hx : f x = x) (hy : f y = y)
    (hx' : f (β * x + α) = β * x + α)
    (hy' : f (β * y + α) = β * y + α) : f α = α ∧ f β = β := by
  simp only [map_add, map_mul, hx, hy] at hx' hy'
  have hb : f β = β := by
    apply (mul_right_cancel₀ (sub_ne_zero.mpr hxy))
    linear_combination hx' - hy'
  refine ⟨?_, hb⟩
  rw [hb] at hx'
  linear_combination hx'

open scoped Classical in
private lemma affine_stabilizer {E : Type*} [Field E] (f : E →+* E)
    (h2 : (2 : E) ≠ 0) (b : E) (hb : f b ≠ b) (α β : E) (hβ : β ≠ 0)
    (h : ∀ x ∈ ({0, 1, (2 : E)⁻¹, b} : Finset E),
      β * x + α ∈ ({0, 1, (2 : E)⁻¹, b} : Finset E)) :
    α = 0 ∧ β = 1 := by
  let T : Finset E := {0, 1, (2 : E)⁻¹, b}
  have hm : ∀ x ∈ T, f x = x ∨ x = b := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (map_zero f)
    · exact Or.inl (map_one f)
    · exact Or.inl (by rw [map_inv₀, map_ofNat])
    · exact Or.inr rfl
  have hi : Function.Injective (fun x : E => β * x + α) := by
    intro x y he
    exact mul_left_cancel₀ hβ (add_right_cancel he)
  have ht0 : (0 : E) ∈ T := by simp [T]
  have ht1 : (1 : E) ∈ T := by simp [T]
  have hth : (2 : E)⁻¹ ∈ T := by simp [T]
  have hh0 : (2 : E)⁻¹ ≠ 0 := inv_ne_zero h2
  have hh1 : (2 : E)⁻¹ ≠ 1 := by
    intro he
    have he' := inv_eq_one.mp he
    exact one_ne_zero (by linear_combination he')
  have hfix : f α = α ∧ f β = β := by
    rcases hm _ (h _ ht0) with h0 | h0
    · rcases hm _ (h _ ht1) with h1 | h1
      · exact affine_two_fixed f α β 0 1 zero_ne_one (map_zero f) (map_one f) h0 h1
      · have hh : f (β * (2 : E)⁻¹ + α) = β * (2 : E)⁻¹ + α := by
          rcases hm _ (h _ hth) with hh | hh
          · exact hh
          · exact (hh1 (hi (hh.trans h1.symm))).elim
        exact affine_two_fixed f α β 0 (2 : E)⁻¹ hh0.symm
          (map_zero f) (by rw [map_inv₀, map_ofNat]) h0 hh
    · have h1 : f (β * 1 + α) = β * 1 + α := by
        rcases hm _ (h _ ht1) with h1 | h1
        · exact h1
        · exact (one_ne_zero (hi (h1.trans h0.symm))).elim
      have hh : f (β * (2 : E)⁻¹ + α) = β * (2 : E)⁻¹ + α := by
        rcases hm _ (h _ hth) with hh | hh
        · exact hh
        · exact (hh0 (hi (hh.trans h0.symm))).elim
      exact affine_two_fixed f α β 1 (2 : E)⁻¹ hh1.symm
        (map_one f) (by rw [map_inv₀, map_ofNat]) h1 hh
  have hbe : β * b + α = b := by
    rcases hm _ (h b (by simp)) with he | he
    · have hfb : f b = b := by
        apply (mul_left_cancel₀ hβ)
        simp only [map_add, map_mul, hfix.1, hfix.2] at he
        exact add_right_cancel he
      exact (hb hfb).elim
    · exact he
  have hfbe := congrArg f hbe
  simp only [map_add, map_mul, hfix.1, hfix.2] at hfbe
  have hb1 : β = 1 := by
    apply (mul_right_cancel₀ (sub_ne_zero.mpr hb))
    linear_combination hfbe - hbe
  refine ⟨?_, hb1⟩
  rw [hb1] at hbe
  linear_combination hbe

open scoped Classical in
private lemma affine_images_injective {E : Type*} [Field E] (f : E →+* E)
    (h2 : (2 : E) ≠ 0) (b : E) (hb : f b ≠ b)
    (α β α' β' : E) (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    (h : ({0, 1, (2 : E)⁻¹, b} : Finset E).image (fun x => β * x + α) =
      ({0, 1, (2 : E)⁻¹, b} : Finset E).image (fun x => β' * x + α')) :
    α = α' ∧ β = β' := by
  obtain ⟨ha, hb'⟩ := affine_stabilizer f h2 b hb ((α - α') / β') (β / β')
    (div_ne_zero hβ hβ') (by
      intro x hx
      have hm : β * x + α ∈ ({0, 1, (2 : E)⁻¹, b} : Finset E).image
          (fun x => β' * x + α') := h ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
      have he' : β / β' * x + (α - α') / β' = y := by
        apply (mul_left_cancel₀ hβ')
        field_simp [hβ']
        linear_combination -he
      rw [he']
      exact hy)
  constructor
  · exact sub_eq_zero.mp ((div_eq_zero_iff).mp ha |>.resolve_right hβ')
  · exact (div_eq_one_iff_eq hβ').mp hb'

private noncomputable def leftShift {K L : Type*} [Field K] [Field L] [Algebra K L]
    (β : Lˣ) (c : Kˣ) (α : L) (u : L × Kˣ) : L × Kˣ :=
  ((β : L) * u.1 + α, Units.map (Algebra.norm K) β * c * u.2)

private def rightShift {K L : Type*} [Field K] [Field L]
    (β : Lˣ) (c : Kˣ) (α : L) (v : L × Kˣ) : L × Kˣ :=
  ((β : L) * v.1 - α, c⁻¹ * v.2)

private lemma leftShift_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (β : Lˣ) (c : Kˣ) (α : L) : Function.Injective (leftShift β c α) := by
  intro u v he
  apply Prod.ext
  · exact mul_left_cancel₀ β.ne_zero (add_right_cancel (congrArg Prod.fst he))
  · exact mul_left_cancel (congrArg Prod.snd he)

private lemma rightShift_injective {K L : Type*} [Field K] [Field L]
    (β : Lˣ) (c : Kˣ) (α : L) : Function.Injective (rightShift β c α) := by
  intro u v he
  apply Prod.ext
  · exact mul_left_cancel₀ β.ne_zero (sub_left_injective (congrArg Prod.fst he))
  · exact mul_left_cancel (congrArg Prod.snd he)

private lemma shift_adjacency {K L : Type*} [Field K] [Field L] [Algebra K L]
    (β : Lˣ) (c : Kˣ) (α : L) (u v : L × Kˣ)
    (h : Algebra.norm K (u.1 + v.1) = (u.2 : K) * (v.2 : K)) :
    Algebra.norm K ((leftShift β c α u).1 + (rightShift β c α v).1) =
      ((leftShift β c α u).2 : K) * ((rightShift β c α v).2 : K) := by
  simp only [leftShift, rightShift, Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val]
  rw [show (β : L) * u.1 + α + ((β : L) * v.1 - α) =
      (β : L) * (u.1 + v.1) by ring, map_mul, h]
  field_simp [c.ne_zero]

open scoped Classical in
private lemma shifted_left_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : L →+* L) (h2 : (2 : L) ≠ 0) (b : L) (hb : f b ≠ b)
    (U : Finset (L × Kˣ)) (hU : U.card = 4)
    (hUf : U.image Prod.fst = {0, 1, (2 : L)⁻¹, b}) :
    Function.Injective (fun t : (Lˣ × Kˣ) × L => U.image (leftShift t.1.1 t.1.2 t.2)) := by
  classical
  have hb0 : b ≠ 0 := by intro he; exact hb (by rw [he, map_zero])
  have hb1 : b ≠ 1 := by intro he; exact hb (by rw [he, map_one])
  have hbh : b ≠ (2 : L)⁻¹ := by
    intro he
    exact hb (by rw [he, map_inv₀, map_ofNat])
  have hh0 : (2 : L)⁻¹ ≠ 0 := inv_ne_zero h2
  have hh1 : (2 : L)⁻¹ ≠ 1 := by
    intro he
    have he' := inv_eq_one.mp he
    exact one_ne_zero (by linear_combination he')
  have hUi : Set.InjOn Prod.fst (U : Set (L × Kˣ)) := by
    apply Finset.card_image_iff.mp
    rw [hUf, hU]
    simp [hb0.symm, hb1.symm, hbh.symm, hh0.symm, hh1.symm]
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  rintro ⟨⟨β, c⟩, α⟩ ⟨⟨β', c'⟩, α'⟩ he
  have hf := congrArg (Finset.image Prod.fst) he
  have he' : ({0, 1, (2 : L)⁻¹, b} : Finset L).image (fun x => (β : L) * x + α) =
      ({0, 1, (2 : L)⁻¹, b} : Finset L).image (fun x => (β' : L) * x + α') := by
    simpa only [← hUf, Finset.image_image, Function.comp_def, leftShift] using hf
  obtain ⟨haa, hbb⟩ := affine_images_injective f h2 b hb α β α' β'
    β.ne_zero β'.ne_zero he'
  have hββ : β = β' := Units.ext hbb
  subst α'
  subst β'
  have hcc : c = c' := by
    obtain ⟨u, hu⟩ := hUne
    change U.image (leftShift β c α) = U.image (leftShift β c' α) at he
    have hu' : leftShift β c α u ∈ U.image (leftShift β c' α) :=
      he ▸ Finset.mem_image_of_mem _ hu
    obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hu'
    have hfst : v.1 = u.1 := mul_left_cancel₀ β.ne_zero
      (add_right_cancel (congrArg Prod.fst hev))
    have hvu : v = u := hUi hv hu hfst
    rw [hvu] at hev
    have hs := congrArg Prod.snd hev
    change Units.map (Algebra.norm K) β * c' * u.2 =
      Units.map (Algebra.norm K) β * c * u.2 at hs
    exact (mul_left_cancel (mul_right_cancel hs)).symm
  subst c'
  rfl

open scoped Classical in
private lemma amplify_seed {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (f : L →+* L) (h2 : (2 : L) ≠ 0)
    (b : L) (hb : f b ≠ b) (U V : Finset (L × Kˣ))
    (hUf : U.image Prod.fst = {0, 1, (2 : L)⁻¹, b}) (hU : U.card = 4)
    (hV : V.card = 6)
    (hadj : ∀ u ∈ U, ∀ v ∈ V, Algebra.norm K (u.1 + v.1) = (u.2 : K) * (v.2 : K)) :
    (Fintype.card L - 1) * (Fintype.card K - 1) * (Fintype.card L - 24) ≤
      Nat.card (NormBicliques K L) := by
  classical
  let : Fintype (NormBicliques K L) := by unfold NormBicliques; infer_instance
  let bad : Lˣ × Kˣ → Finset L := fun t =>
    (U ×ˢ V).image (fun uv => (t.1 : L) * (uv.2.1 - uv.1.1) / 2)
  let good : Lˣ × Kˣ → Finset L := fun t => Finset.univ \ bad t
  have hbad : ∀ t, (bad t).card ≤ 24 := by
    intro t
    exact (Finset.card_image_le).trans (by rw [Finset.card_product, hU, hV])
  have hgood : ∀ t, Fintype.card L - 24 ≤ (good t).card := by
    intro t
    exact (Nat.sub_le_sub_left (hbad t) _).trans (by
      simpa only [Finset.card_univ] using Finset.le_card_sdiff (bad t) Finset.univ)
  have hdis : ∀ (t : Lˣ × Kˣ) (α : good t),
      Disjoint (U.image (leftShift t.1 t.2 α)) (V.image (rightShift t.1 t.2 α)) := by
    intro t α
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hy
    have hα : (α : L) = (t.1 : L) * (v.1 - u.1) / 2 := by
      apply (eq_div_iff h2).2
      have hh := congrArg Prod.fst he
      change (t.1 : L) * v.1 - (α : L) = (t.1 : L) * u.1 + (α : L) at hh
      linear_combination -hh
    have hnot := (Finset.mem_sdiff.mp α.property).2
    apply hnot
    rw [hα]
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  let build : (Σ t : Lˣ × Kˣ, good t) → NormBicliques K L := fun a =>
    ⟨(U.image (leftShift a.1.1 a.1.2 a.2), V.image (rightShift a.1.1 a.1.2 a.2)),
      by rw [Finset.card_image_of_injective _ (leftShift_injective ..), hU],
      by rw [Finset.card_image_of_injective _ (rightShift_injective ..), hV],
      hdis a.1 a.2,
      by
        intro u hu v hv
        change u ∈ U.image (leftShift a.1.1 a.1.2 a.2) at hu
        change v ∈ V.image (rightShift a.1.1 a.1.2 a.2) at hv
        obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
        exact shift_adjacency a.1.1 a.1.2 a.2 u0 v0 (hadj u0 hu0 v0 hv0)⟩
  have hbuild : Function.Injective build := by
    intro a a' he
    have hh := congrArg (fun s : NormBicliques K L => s.val.1) he
    have hparams : (a.1, (a.2 : L)) = (a'.1, (a'.2 : L)) :=
      shifted_left_injective f h2 b hb U hU hUf hh
    have ht := congrArg Prod.fst hparams
    have hα := congrArg Prod.snd hparams
    rcases a with ⟨t, α⟩
    rcases a' with ⟨t', α'⟩
    dsimp at ht hα
    subst t'
    congr 1
    exact Subtype.ext hα
  have hcount : (Fintype.card L - 1) * (Fintype.card K - 1) * (Fintype.card L - 24) ≤
      Fintype.card (Σ t : Lˣ × Kˣ, good t) := by
    rw [Fintype.card_sigma]
    calc
      _ = ∑ t : Lˣ × Kˣ, (Fintype.card L - 24) := by
        simp [Fintype.card_prod, Fintype.card_units]
      _ ≤ _ := Finset.sum_le_sum (fun t _ => by
        simpa only [Fintype.card_coe] using hgood t)
  exact hcount.trans (by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective build hbuild)

private theorem card_normBicliques_lowerBound (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP K p]
    (hK : Fintype.card K = p ^ k) (hL : Fintype.card L = (p ^ k) ^ 3) :
    ((p ^ k) ^ 3 - 1) * (p ^ k - 1) * ((p ^ k) ^ 3 - 24) ≤
      Nat.card (NormBicliques K L) := by
  classical
  let : CharP L p := charP_of_injective_algebraMap' K p
  obtain ⟨b, U, V, hb, hUf, hU, hV, hadj⟩ := seed_vertices p k hk hp2 hp3 K L hK hL
  have h := amplify_seed (iterateFrobenius L p k)
    (field_small_nonzero p hp2 hp3 L).1 b hb U V hUf hU hV hadj
  simpa only [hK, hL] using h

private def normBicliquesEquiv (K L : Type*) [Field K] [Field L] [Algebra K L] :
    NormBicliques K L ≃ {st : Finset (L × Kˣ) × Finset (L × Kˣ) //
      st.1.card = 4 ∧ st.2.card = 6 ∧
        (projectiveNormGraph K L).IsCompleteBetween ↑st.1 ↑st.2} :=
  Equiv.subtypeEquivRight fun st => by
    constructor
    · rintro ⟨h4, h6, hdisj, hnorm⟩
      refine ⟨h4, h6, fun u hu v hv => projectiveNormGraph_adj.mpr ⟨?_, hnorm u hu v hv⟩⟩
      rintro rfl
      exact Finset.disjoint_left.mp hdisj hu hv
    · rintro ⟨h4, h6, hc⟩
      exact ⟨h4, h6, Finset.disjoint_coe.mp hc.disjoint,
        fun u hu v hv => (projectiveNormGraph_adj.mp (hc hu hv)).2⟩

/-- For a prime `p` different from two and three and fields of sizes `q = p^k` and `q³`,
at least `(q³ - 1)(q - 1)(q³ - 24)` pairs of four and six vertices in the projective norm
graph have every cross edge. The parts are distinguished by size. Edges within a part do
not affect the count. -/
public theorem projectiveNormGraph_card_isCompleteBetween_ge (p k : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (hK : Nat.card K = p ^ k) (hL : Nat.card L = (p ^ k) ^ 3) :
    ((p ^ k) ^ 3 - 1) * (p ^ k - 1) * ((p ^ k) ^ 3 - 24) ≤
      Nat.card {st : Finset (L × Kˣ) × Finset (L × Kˣ) //
        st.1.card = 4 ∧ st.2.card = 6 ∧
          (projectiveNormGraph K L).IsCompleteBetween ↑st.1 ↑st.2} := by
  have hq : 0 < p ^ k := pow_pos hp.out.pos _
  have : Finite K := (Nat.card_pos_iff.mp (hK ▸ hq)).2
  have : Finite L := (Nat.card_pos_iff.mp (hL ▸ pow_pos hq 3)).2
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  have hK' : Fintype.card K = p ^ k := Nat.card_eq_fintype_card.symm.trans hK
  have hL' : Fintype.card L = (p ^ k) ^ 3 := Nat.card_eq_fintype_card.symm.trans hL
  have hk : 0 < k := by
    by_cases h : k = 0
    · have hcard : 1 < Fintype.card K := Fintype.one_lt_card
      rw [hK', h, pow_zero] at hcard
      exact (lt_irrefl 1 hcard).elim
    · exact Nat.pos_of_ne_zero h
  have hcharPrime : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have hcharDiv : ringChar K ∣ p ^ k := by
    rw [← hK', ← CharP.cast_eq_zero_iff K (ringChar K)]
    exact FiniteField.cast_card_eq_zero K
  have hchar : ringChar K = p :=
    (Nat.dvd_prime_two_le hp.out hcharPrime.two_le).mp (hcharPrime.dvd_of_dvd_pow hcharDiv)
  let : CharP K p := ringChar.of_eq hchar
  rw [← Nat.card_congr (normBicliquesEquiv K L)]
  exact card_normBicliques_lowerBound p k hk hp2 hp3 K L hK' hL'

end SimpleGraph
