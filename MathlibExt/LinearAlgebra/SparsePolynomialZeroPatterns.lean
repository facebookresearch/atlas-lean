/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Counting sparse nonzero patterns of polynomials

To each realized support $S$ associate the product of the polynomials indexed by $S$. At a
point realizing $T$ the product is nonzero exactly when $S\subseteq T$, so distinct realized
patterns give linearly independent products. A total-degree bound then limits their number.
-/

open MvPolynomial Finset

namespace SparsePattern

private abbrev P (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

private def Realized {K : Type*} [Field K] {n h : ℕ} (f : Fin h → P K n)
    (S : Finset (Fin h)) : Prop :=
  ∃ u : Fin n → K, ∀ j, j ∈ S ↔ MvPolynomial.eval u (f j) ≠ 0

/- The products indexed by distinct realized nonzero patterns are linearly independent. -/
private theorem independent_products {K : Type*} [Field K] {n h : ℕ} (f : Fin h → P K n)
    (S : Finset (Finset (Fin h))) (hS : ∀ s ∈ S, Realized f s) :
    LinearIndependent K (fun s : S ↦ ∏ i ∈ s.val, f i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc r
  by_contra hr
  let support := Finset.univ.filter fun t : S ↦ c t ≠ 0
  have hmem (t : S) : t ∈ support ↔ c t ≠ 0 := by simp [support]
  obtain ⟨s, hs, hmin⟩ := support.exists_min_image (fun t ↦ t.val.card) ⟨r, (hmem r).2 hr⟩
  obtain ⟨u, hu⟩ := hS s.val s.property
  -- At the witness for `s`, a pattern product survives exactly for subsets of `s`.
  have hprod (t : S) : (∏ i ∈ t.val, MvPolynomial.eval u (f i)) ≠ 0 ↔ t.val ⊆ s.val := by
    rw [Finset.prod_ne_zero_iff]
    exact ⟨fun ht i hi ↦ (hu i).2 (ht i hi), fun ht i hi ↦ (hu i).1 (ht hi)⟩
  have heval := congrArg (MvPolynomial.eval u) hc
  simp only [map_sum, MvPolynomial.smul_eval, map_prod, map_zero] at heval
  rw [Finset.sum_eq_single s] at heval
  · exact (mul_ne_zero ((hmem s).1 hs) ((hprod s).2 Subset.rfl)) heval
  · intro t _ hts
    by_contra hn
    obtain ⟨hct, hpt⟩ := mul_ne_zero_iff.mp hn
    exact hts (Subtype.ext (Finset.eq_of_subset_of_card_le ((hprod t).1 hpt)
      (hmin t ((hmem t).2 hct))))
  · simp

/- The space of polynomials in `n` variables of total degree at most `D` has dimension
at most `Nat.choose (n + D) n`. -/
private theorem degree_dim_le (K : Type*) [Field K] (n D : ℕ) :
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin n) K D) ≤ (n + D).choose n := by
  classical
  let S : Set (Fin n →₀ ℕ) := {a | a.degree ≤ D}
  -- The extra coordinate records the unused degree, making the sum exactly `D`.
  let pad (a : S) : {v : Fin (n + 1) → ℕ // ∑ i, v i = D} :=
    ⟨Fin.cons (D - a.val.degree) (fun i => a.val i), by
      rw [Fin.sum_univ_succ]
      simpa [← Finsupp.degree_eq_sum] using Nat.sub_add_cancel (show a.val.degree ≤ D from a.2)⟩
  have hinj : Function.Injective pad := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg (fun v : {v : Fin (n + 1) → ℕ // ∑ j, v j = D} => v.val i.succ) h
  calc
    _ = Nat.card S := Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K S)
    _ ≤ Nat.card (Sym (Fin (n + 1)) D) :=
      Nat.card_le_card_of_injective _ ((Sym.equivNatSumOfFintype _ D).symm.injective.comp hinj)
    _ = (n + D).choose n := by
      rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
        show n + 1 + D - 1 = n + D by omega, Nat.choose_symm_add]

end SparsePattern

open SparsePattern in
/-- **Sparse polynomial zero-pattern bound.** For $h$ polynomials of total degree at most $d$ in
$n$ variables over a field, at most $\binom{n+md}{n}$ distinct nonzero-index sets of size at most
$m$ occur when all $h$ polynomials are evaluated at one point.

Source: M. Pourmoradnasseri and D. O. Theis, *The (Minimum) Rank of Typical Fooling-Set
Matrices*, Computer Science – Theory and Applications, CSR 2017, Springer (2017), 273–284
([DOI](https://doi.org/10.1007/978-3-319-58747-9_24)), read in
[arXiv:1608.07038v2, Theorem 10, p. 6](https://arxiv.org/pdf/1608.07038v2#page=6) and
[Appendix B, p. 10](https://arxiv.org/pdf/1608.07038v2#page=10). They state it as a theorem of
Rónyai, Babai and Ganapathy, noting after Hall, Hogben, Martin and Shader that it is implicit in
the proof of their Theorem 1.1, and repeat that proof in Appendix B. The source assumes $h\ge n$;
the argument here gives the bound without that hypothesis. -/
public theorem MvPolynomial.ncard_sparse_eval_patterns_le_choose {K : Type*} [Field K]
    {n h d m : ℕ} (f : Fin h → MvPolynomial (Fin n) K) (hd : ∀ j, (f j).totalDegree ≤ d) :
    ({s : Finset (Fin h) | s.card ≤ m ∧
      ∃ u : Fin n → K, ∀ j, j ∈ s ↔ MvPolynomial.eval u (f j) ≠ 0}).ncard ≤
      (n + m * d).choose n := by
  classical
  let T := {s : Finset (Fin h) | s.card ≤ m ∧ Realized f s}
  let S := T.toFinset
  have hS (s : S) : s.val.card ≤ m ∧ Realized f s.val := Set.mem_toFinset.mp s.property
  let V := restrictTotalDegree (Fin n) K (m * d)
  let g (s : S) : V := ⟨∏ j ∈ s.val, f j, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    calc
      _ ≤ ∑ j ∈ s.val, (f j).totalDegree := totalDegree_finsetProd s.val f
      _ ≤ ∑ _j ∈ s.val, d := Finset.sum_le_sum fun j _ ↦ hd j
      _ = s.val.card * d := by simp
      _ ≤ m * d := Nat.mul_le_mul_right _ (hS s).1⟩
  have hg : LinearIndependent K g :=
    LinearIndependent.of_comp V.subtype (independent_products f S fun s hs ↦ (hS ⟨s, hs⟩).2)
  have hc : Fintype.card S ≤ Module.finrank K V := hg.fintype_card_le_finrank
  have hdim := degree_dim_le K n (m * d)
  change T.ncard ≤ _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe, S, Set.toFinset_card] using hc.trans hdim
