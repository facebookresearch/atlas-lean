/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovCongruence
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessStep
import Mathlib.Tactic.LinearCombination


/-!
# Uniqueness from the generalized Markov congruence

This module defines `HasUniqueMaxGenMarkovTriple` and proves uniqueness when the
quadratic congruence has at most two solutions and the Markov number differs from
`1` and `k + 2`. Middle Cohn matrices give bounded congruence roots; reflecting
the path exchanges the endpoints and the two roots. The root count therefore
determines the middle matrix and its path. An endpoint occurring in the Markov
tree supplies a maximal witness.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.5.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Unique maximal generalized Markov triple.** Let $k$ and $b$ be natural numbers. The number
$b$ is the maximum of a unique $k$-generalized Markov triple up to order if there is a
$k$-generalized Markov triple $(a, b, c)$ with $a \le b$ and $c \le b$, and every
$k$-generalized Markov triple $(a', b, c')$ with $a' \le b$ and $c' \le b$ satisfies
$(a', c') = (a, c)$ or $(a', c') = (c, a)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Conjecture 1.8. -/
public def HasUniqueMaxGenMarkovTriple (k b : ℕ) : Prop :=
  ∃ a c, IsGenMarkovTriple k a b c ∧ a ≤ b ∧ c ≤ b ∧
    ∀ a' c', IsGenMarkovTriple k a' b c' → a' ≤ b → c' ≤ b →
      (a' = a ∧ c' = c) ∨ (a' = c ∧ c' = a)

private def reflectMatrix (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  let J : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; -(2 + 3 * (k : ℤ)), 1]
  J * M.adjugate * J

private theorem reflectMatrix_entries (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    reflectMatrix k M 0 0 = M 1 1 - (2 + 3 * (k : ℤ)) * M 0 1 ∧
    reflectMatrix k M 0 1 = M 0 1 := by
  simp [reflectMatrix, Matrix.adjugate_fin_two]
  ring

private theorem reflectMatrix_product (k : ℕ) (P Q : Matrix (Fin 2) (Fin 2) ℤ) :
    reflectMatrix k (P * Q - genCohnS k) =
      reflectMatrix k Q * reflectMatrix k P - genCohnS k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectMatrix, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      genCohnS] <;> ring

private theorem reflectMatrix_root (k : ℕ) :
    reflectMatrix k (genCohnP1 k (-(k : ℤ))) = genCohnQ1 k (-(k : ℤ)) ∧
    reflectMatrix k (genCohnQ1 k (-(k : ℤ))) = genCohnP1 k (-(k : ℤ)) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [reflectMatrix, genCohnP1, genCohnQ1, Matrix.adjugate_fin_two] <;> ring

private def interior (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  0 < M 0 0 ∧ M 0 0 + k < M 0 1

private theorem cohn_trace_entries {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGenCohnMatrix k M) :
    M 1 1 = (3 + 3 * (k : ℤ)) * M 0 1 - k - M 0 0 := by
  obtain ⟨_, n, hn, _, ht⟩ := hM
  rw [← hn, Matrix.trace_fin_two] at ht
  linarith

private theorem interior_reflect {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGenCohnMatrix k M) (h : interior k M) : interior k (reflectMatrix k M) := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨he, hn⟩ := reflectMatrix_entries k M
  have ht := cohn_trace_entries hM
  dsimp [interior]
  rw [he, hn]
  constructor <;> linarith

private theorem interior_lower {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGenCohnMatrix k M) (h : interior k M) :
    (2 + 3 * (k : ℤ)) * M 0 0 - 1 ≤ M 1 0 ∧ k < M 1 0 := by
  obtain ⟨hu, hv⟩ := h
  have hk := Int.natCast_nonneg k
  have hn : 0 < M 0 1 := by omega
  have ht := cohn_trace_entries hM
  have hd := hM.det_eq_one
  rw [Matrix.det_fin_two] at hd
  have hdiag : (2 + 3 * (k : ℤ)) * M 0 1 ≤ M 1 1 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hdiag hu.le
  have hb : (2 + 3 * (k : ℤ)) * M 0 0 - 1 ≤ M 1 0 := by
    by_contra hh
    have hz : M 1 0 ≤ (2 + 3 * (k : ℤ)) * M 0 0 - 2 := by omega
    have hm := mul_le_mul_of_nonneg_left hz hn.le
    nlinarith
  exact ⟨hb, by nlinarith [mul_nonneg hk (by omega : 0 ≤ M 0 0 - 1)]⟩

private theorem interior_product_pos {k : ℕ} {P Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsGenCohnMatrix k Q) (hP : interior k P) (hQi : interior k Q) :
    0 < (P * Q - genCohnS k) 0 0 := by
  have hk := Int.natCast_nonneg k
  have hq := (interior_lower hQ hQi).2
  have hp0 := hP.1
  have hq0 := hQi.1
  have hp1 : 1 ≤ P 0 1 := by have := hP.2; omega
  have hm := mul_le_mul_of_nonneg_right hp1 (by omega : 0 ≤ Q 1 0)
  have hu := mul_pos hp0 hq0
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, genCohnS]
  change 0 < P 0 0 * Q 0 0 + P 0 1 * Q 1 0 - k
  nlinarith

private theorem interior_left_root_pos {k : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsGenCohnMatrix k Q) (h : interior k Q) :
    0 < (genCohnP1 k (-(k : ℤ)) * Q - genCohnS k) 0 0 := by
  have hl := (interior_lower hQ h).1
  have hk := Int.natCast_nonneg k
  have hu : 1 ≤ Q 0 0 := by have := h.1; omega
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [genCohnP1, genCohnS, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  nlinarith [mul_nonneg hk (by omega : 0 ≤ Q 0 0 - 1)]

private theorem interior_right_root_pos {k : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (h : interior k Q) :
    0 < (Q * genCohnQ1 k (-(k : ℤ)) - genCohnS k) 0 0 := by
  have hk := Int.natCast_nonneg k
  have hu := h.1
  have hn : 1 ≤ Q 0 1 := by have := h.2; omega
  have hm := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * (k : ℤ) + 1)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [genCohnQ1, genCohnS]
  nlinarith

private theorem reflectMatrix_cohn {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGenCohnMatrix k M) : IsGenCohnMatrix k (reflectMatrix k M) := by
  obtain ⟨hd, n, hn, hm, ht⟩ := hM
  refine ⟨?_, n, (reflectMatrix_entries k M).2.trans hn, hm, ?_⟩
  · have he : (reflectMatrix k M).det = M.det := by
      simp [reflectMatrix, Matrix.adjugate_fin_two, Matrix.det_fin_two]
      ring
    exact he.trans hd
  · have he : (reflectMatrix k M).trace = M.trace := by
      simp [reflectMatrix, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
      ring
    exact he.trans ht

private theorem interior_of_pos_reflect {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGenCohnMatrix k M) (hp : 0 < M 0 0)
    (hr : 0 < reflectMatrix k M 0 0) : interior k M := by
  have he := (reflectMatrix_entries k M).1
  have ht := cohn_trace_entries hM
  exact ⟨hp, by linarith⟩

private theorem interior_children {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : IsGenCohnTriple k P Q R a b c)
    (hP : P = genCohnP1 k (-(k : ℤ)) ∨ interior k P) (hQ : interior k Q)
    (hR : R = genCohnQ1 k (-(k : ℤ)) ∨ interior k R) :
    interior k (P * Q - genCohnS k) ∧ interior k (Q * R - genCohnS k) := by
  have hfQ := interior_reflect hT.2.1 hQ
  have hcP := hT.1
  have hcQ := hT.2.1
  have hcR := hT.2.2.1
  constructor
  · apply interior_of_pos_reflect hT.step.1.2.1
    · rcases hP with rfl | hi
      · exact interior_left_root_pos hcQ hQ
      · exact interior_product_pos hcQ hi hQ
    · rw [reflectMatrix_product]
      rcases hP with rfl | hi
      · rw [(reflectMatrix_root k).1]
        exact interior_right_root_pos hfQ
      · exact interior_product_pos (reflectMatrix_cohn hcP) hfQ (interior_reflect hcP hi)
  · apply interior_of_pos_reflect hT.step.2.2.1
    · rcases hR with rfl | hi
      · exact interior_right_root_pos hQ
      · exact interior_product_pos hcR hQ hi
    · rw [reflectMatrix_product]
      rcases hR with rfl | hi
      · rw [(reflectMatrix_root k).2]
        exact interior_left_root_pos (reflectMatrix_cohn hcQ) hfQ
      · exact interior_product_pos (reflectMatrix_cohn hcQ) (interior_reflect hcR hi) hfQ

private theorem tree_interior (k : ℕ) (w : List Bool) :
    let T := genCohnTree k (-(k : ℤ)) w
    (T.1 = genCohnP1 k (-(k : ℤ)) ∨ interior k T.1) ∧ interior k T.2.1 ∧
      (T.2.2 = genCohnQ1 k (-(k : ℤ)) ∨ interior k T.2.2) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [genCohnTree_foldl]
    simp only [List.foldl_nil]
    refine ⟨Or.inl rfl, ?_, Or.inl rfl⟩
    dsimp [interior]
    simp [genCohnS, Matrix.mul_apply, Fin.sum_univ_two]
    constructor <;> nlinarith [Int.natCast_nonneg k]
  | append_singleton w d ih =>
    have hc := genCohnTree_isGenCohnTriple k (-(k : ℤ)) w
    have hstep := interior_children hc ih.1 ih.2.1 ih.2.2
    have he : genCohnTree k (-(k : ℤ)) (w ++ [d]) =
        genCohnStep k d (genCohnTree k (-(k : ℤ)) w) := by
      simpa only [genCohnTree, List.cons_append] using
        wideGenCohnTree_append_singleton k (-(k : ℤ)) (false :: w) d
    rw [he]
    cases d
    · exact ⟨ih.1, hstep.1, Or.inr ih.2.1⟩
    · exact ⟨Or.inr ih.2.1, hstep.2, ih.2.2⟩

private theorem tree_reflection (k : ℕ) (w : List Bool) :
    (reflectMatrix k (genCohnTree k (-(k : ℤ)) w).2.2,
      reflectMatrix k (genCohnTree k (-(k : ℤ)) w).2.1,
      reflectMatrix k (genCohnTree k (-(k : ℤ)) w).1) =
      genCohnTree k (-(k : ℤ)) (w.map Bool.not) := by
  have hs (v : List Bool) (d : Bool) : genCohnTree k (-(k : ℤ)) (v ++ [d]) =
      genCohnStep k d (genCohnTree k (-(k : ℤ)) v) := by
    simpa only [genCohnTree, List.cons_append] using
      wideGenCohnTree_append_singleton k (-(k : ℤ)) (false :: v) d
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, genCohnTree_foldl, List.foldl_nil]
    change (reflectMatrix k (genCohnQ1 k (-(k : ℤ))),
      reflectMatrix k (genCohnP1 k (-(k : ℤ)) * genCohnQ1 k (-(k : ℤ)) - genCohnS k),
      reflectMatrix k (genCohnP1 k (-(k : ℤ)))) = _
    rw [reflectMatrix_product, (reflectMatrix_root k).1, (reflectMatrix_root k).2]
    rfl
  | append_singleton w d ih =>
    rw [List.map_append, List.map_singleton, hs, hs, ← ih]
    cases d <;> simp only [genCohnStep, Bool.not_false, Bool.not_true,
      reflectMatrix_product]

private theorem cohn_matrix_ext {k : ℕ} {P Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsGenCohnMatrix k P) (hQ : IsGenCohnMatrix k Q)
    (hn : 0 < P 0 1) (h0 : P 0 0 = Q 0 0) (h1 : P 0 1 = Q 0 1) : P = Q := by
  have hdiag : P 1 1 = Q 1 1 := by
    rw [cohn_trace_entries hP, cohn_trace_entries hQ, h0, h1]
  have hdet := hP.det_eq_one.trans hQ.det_eq_one.symm
  rw [Matrix.det_fin_two, Matrix.det_fin_two, ← h0, ← h1, ← hdiag] at hdet
  have hlow : P 1 0 = Q 1 0 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · exact hlow
  · exact hdiag

private def treeResidue (k : ℕ) (w : List Bool) : ℕ :=
  ((genCohnTree k (-(k : ℤ)) w).2.1 0 0).toNat

private theorem tree_root_mem (k : ℕ) (w : List Bool) :
    treeResidue k w ∈ (Finset.range (genMarkovTree k w).2.1).filter
      (fun x => (genMarkovTree k w).2.1 ∣ x ^ 2 + k * x + 1) := by
  have hc := genCohnTree_isGenCohnTriple k (-(k : ℤ)) w
  have hi := (tree_interior k w).2.1
  have hq := hc.upper_right_entries.2.1
  have ht := cohn_trace_entries hc.2.1
  have hd := hc.2.1.det_eq_one
  rw [Matrix.det_fin_two] at hd
  have hx : ((treeResidue k w : ℕ) : ℤ) = (genCohnTree k (-(k : ℤ)) w).2.1 0 0 :=
    Int.toNat_of_nonneg hi.1.le
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_range.mpr
    have : ((treeResidue k w : ℕ) : ℤ) < (genMarkovTree k w).2.1 := by
      rw [hx, ← hq]
      have := hi.2
      have := Int.natCast_nonneg k
      omega
    exact_mod_cast this
  · apply Int.natCast_dvd_natCast.mp
    push_cast
    rw [hx]
    refine ⟨(3 + 3 * (k : ℤ)) * (genCohnTree k (-(k : ℤ)) w).2.1 0 0 -
      (genCohnTree k (-(k : ℤ)) w).2.1 1 0, ?_⟩
    rw [← hq]
    linear_combination -hd + (genCohnTree k (-(k : ℤ)) w).2.1 0 0 * ht

private theorem tree_roots_distinct (k : ℕ) (w : List Bool)
    (hb : (genMarkovTree k w).2.1 ≠ k + 2) :
    treeResidue k w ≠ treeResidue k (w.map Bool.not) := by
  intro he
  have hc := genCohnTree_isGenCohnTriple k (-(k : ℤ)) w
  have hc' := genCohnTree_isGenCohnTriple k (-(k : ℤ)) (w.map Bool.not)
  have hr := congrArg (fun T => T.2.1) (tree_reflection k w)
  dsimp only at hr
  have h0 : (genCohnTree k (-(k : ℤ)) w).2.1 0 0 =
      (genCohnTree k (-(k : ℤ)) (w.map Bool.not)).2.1 0 0 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa only [treeResidue, Int.toNat_of_nonneg (tree_interior k w).2.1.1.le,
      Int.toNat_of_nonneg (tree_interior k (w.map Bool.not)).2.1.1.le] using this
  have h1 : (genCohnTree k (-(k : ℤ)) w).2.1 0 1 =
      (genCohnTree k (-(k : ℤ)) (w.map Bool.not)).2.1 0 1 := by
    rw [← hr, (reflectMatrix_entries k _).2]
  have hn : 0 < (genCohnTree k (-(k : ℤ)) w).2.1 0 1 := by
    rw [hc.upper_right_entries.2.1]
    exact_mod_cast hc.2.2.2.2.2.2.2.2.1
  have hm := cohn_matrix_ext hc.2.1 hc'.2.1 hn h0 h1
  have hw := wideGenCohnTree_snd_injective k (-(k : ℤ)) hm
  have hw' : w = w.map Bool.not := (List.cons.inj hw).2
  have hnw : w = [] := by
    cases w with
    | nil => rfl
    | cons d v =>
      have hh := (List.cons.inj hw').1
      cases d <;> simp at hh
  apply hb
  simp [hnw, genMarkovTree_nil]

private theorem tree_same_max {k : ℕ} {v w : List Bool}
    (hn : (genMarkovTree k v).2.1 = (genMarkovTree k w).2.1)
    (hb : (genMarkovTree k w).2.1 ≠ k + 2)
    (hcount : genMarkovCongruenceCount k (genMarkovTree k w).2.1 ≤ 2) :
    genMarkovTree k v = genMarkovTree k w ∨
      genMarkovTree k v = ((genMarkovTree k w).2.2, (genMarkovTree k w).2.1,
        (genMarkovTree k w).1) := by
  have hc := genCohnTree_isGenCohnTriple k (-(k : ℤ)) w
  have hc' := genCohnTree_isGenCohnTriple k (-(k : ℤ)) v
  have hr := congrArg (fun T => T.2.1) (tree_reflection k w)
  dsimp only at hr
  have hn' : (genMarkovTree k (w.map Bool.not)).2.1 = (genMarkovTree k w).2.1 := by
    have ht := genCohnTree_isGenCohnTriple k (-(k : ℤ)) (w.map Bool.not)
    have he := congrArg (fun M => M 0 1) hr
    rw [(reflectMatrix_entries k _).2, hc.upper_right_entries.2.1,
      ht.upper_right_entries.2.1] at he
    exact_mod_cast he.symm
  let S := (Finset.range (genMarkovTree k w).2.1).filter
    (fun x => (genMarkovTree k w).2.1 ∣ x ^ 2 + k * x + 1)
  have hx := tree_root_mem k w
  have hy : treeResidue k (w.map Bool.not) ∈ S := by
    simpa only [hn'] using tree_root_mem k (w.map Bool.not)
  have hz : treeResidue k v ∈ S := by simpa only [hn] using tree_root_mem k v
  have hne := tree_roots_distinct k w hb
  have hpair : {treeResidue k w, treeResidue k (w.map Bool.not)} ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  change S.card ≤ 2 at hcount
  have heq : S = {treeResidue k w, treeResidue k (w.map Bool.not)} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le hpair
    have hc2 : ({treeResidue k w, treeResidue k (w.map Bool.not)} : Finset ℕ).card = 2 := by
      simp [hne]
    simpa only [hc2] using hcount
  rw [heq] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have recover (u : List Bool) (hnu : (genMarkovTree k v).2.1 = (genMarkovTree k u).2.1)
      (hu : treeResidue k v = treeResidue k u) : v = u := by
    have hcu := genCohnTree_isGenCohnTriple k (-(k : ℤ)) u
    have h0 : (genCohnTree k (-(k : ℤ)) v).2.1 0 0 =
        (genCohnTree k (-(k : ℤ)) u).2.1 0 0 := by
      have he := congrArg (fun n : ℕ => (n : ℤ)) hu
      simpa only [treeResidue, Int.toNat_of_nonneg (tree_interior k v).2.1.1.le,
        Int.toNat_of_nonneg (tree_interior k u).2.1.1.le] using he
    have h1 : (genCohnTree k (-(k : ℤ)) v).2.1 0 1 =
        (genCohnTree k (-(k : ℤ)) u).2.1 0 1 := by
      rw [hc'.upper_right_entries.2.1, hcu.upper_right_entries.2.1, hnu]
    have hn0 : 0 < (genCohnTree k (-(k : ℤ)) v).2.1 0 1 := by
      obtain ⟨hi0, hi1⟩ := (tree_interior k v).2.1
      have hk := Int.natCast_nonneg k
      omega
    exact (List.cons.inj (wideGenCohnTree_snd_injective k (-(k : ℤ))
      (cohn_matrix_ext hc'.2.1 hcu.2.1 hn0 h0 h1))).2
  rcases hz with hz | hz
  · exact Or.inl (congrArg (genMarkovTree k) (recover w hn hz))
  · have hv := recover (w.map Bool.not) (hn.trans hn'.symm) hz
    subst v
    right
    have ht := genCohnTree_isGenCohnTriple k (-(k : ℤ)) (w.map Bool.not)
    have he := tree_reflection k w
    have hp := congrArg (fun T => T.1 0 1) he
    have hq := congrArg (fun T => T.2.2 0 1) he
    dsimp only at hp hq
    rw [(reflectMatrix_entries k _).2, hc.upper_right_entries.2.2,
      ht.upper_right_entries.1] at hp
    rw [(reflectMatrix_entries k _).2, hc.upper_right_entries.1,
      ht.upper_right_entries.2.2] at hq
    apply Prod.ext
    · exact_mod_cast hp.symm
    · apply Prod.ext
      · exact hn'
      · exact_mod_cast hq.symm

private theorem tree_max_and_entries (k : ℕ) (w : List Bool) :
    (genMarkovTree k w).1 ≤ (genMarkovTree k w).2.1 ∧
    (genMarkovTree k w).2.2 ≤ (genMarkovTree k w).2.1 ∧
    ((genMarkovTree k w).1 = 1 ∨ ∃ v, (genMarkovTree k v).2.1 = (genMarkovTree k w).1) ∧
    ((genMarkovTree k w).2.2 = 1 ∨ ∃ v, (genMarkovTree k v).2.1 = (genMarkovTree k w).2.2) := by
  have hs (v : List Bool) (d : Bool) : genMarkovTree k (v ++ [d]) =
      genMarkovVieta k d (genMarkovTree k v) := by
    simpa only [genMarkovTree, List.cons_append] using
      wideGenMarkovTree_append_singleton k (false :: v) d
  induction w using List.reverseRecOn with
  | nil => simp [genMarkovTree_nil]
  | append_singleton w d ih =>
    have ht := (genMarkovTree_isGenMarkovTriple_and_once k).1 w
    rw [hs]
    cases d
    · dsimp only [genMarkovVieta]
      have hb : (genMarkovTree k w).2.1 ≤
          ((genMarkovTree k w).1 ^ 2 + k * (genMarkovTree k w).1 *
            (genMarkovTree k w).2.1 + (genMarkovTree k w).2.1 ^ 2) /
            (genMarkovTree k w).2.2 := by
        apply (Nat.le_div_iff_mul_le ht.2.2.1).mpr
        have hm := Nat.mul_le_mul_left (genMarkovTree k w).2.1 ih.2.1
        nlinarith only [hm, Nat.zero_le ((genMarkovTree k w).1 ^ 2),
          Nat.zero_le (k * (genMarkovTree k w).1 * (genMarkovTree k w).2.1)]
      exact ⟨ih.1.trans hb, hb, ih.2.2.1, Or.inr ⟨w, rfl⟩⟩
    · dsimp only [genMarkovVieta]
      have hb : (genMarkovTree k w).2.1 ≤
          ((genMarkovTree k w).2.1 ^ 2 + k * (genMarkovTree k w).2.1 *
            (genMarkovTree k w).2.2 + (genMarkovTree k w).2.2 ^ 2) /
            (genMarkovTree k w).1 := by
        apply (Nat.le_div_iff_mul_le ht.1).mpr
        have hm := Nat.mul_le_mul_left (genMarkovTree k w).2.1 ih.1
        nlinarith only [hm, Nat.zero_le ((genMarkovTree k w).2.2 ^ 2),
          Nat.zero_le (k * (genMarkovTree k w).2.1 * (genMarkovTree k w).2.2)]
      exact ⟨hb, ih.2.1.trans hb, Or.inr ⟨w, rfl⟩, ih.2.2.2⟩

private theorem maximal_witness {k b : ℕ} (hb : IsGenMarkovNumber k b) (hb1 : b ≠ 1) :
    ∃ a c, IsGenMarkovTriple k a b c ∧ a ≤ b ∧ c ≤ b := by
  have of_path (v : List Bool) (hv : (genMarkovTree k v).2.1 = b) :
      ∃ a c, IsGenMarkovTriple k a b c ∧ a ≤ b ∧ c ≤ b := by
    refine ⟨(genMarkovTree k v).1, (genMarkovTree k v).2.2, ?_⟩
    have ht := (genMarkovTree_isGenMarkovTriple_and_once k).1 v
    have hmax := tree_max_and_entries k v
    rw [hv] at ht hmax
    exact ⟨ht, hmax.1, hmax.2.1⟩
  obtain ⟨a, c, ht⟩ := hb
  by_cases hac : a ≤ c
  · by_cases hcb : c ≤ b
    · exact ⟨a, c, ht, hac.trans hcb, hcb⟩
    · have hbc : b < c := by omega
      have hac' : a < c := by
        by_contra hn
        have he : a = c := by omega
        have hp := ht.pairwise_coprime.2.2
        rw [he, Nat.coprime_self] at hp
        have hbpos := ht.2.1
        omega
      have hr : IsGenMarkovTriple k a c b :=
        ⟨ht.1, ht.2.2.1, ht.2.1, by linear_combination ht.2.2.2⟩
      obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a c b hr hac' hbc
      have he := (tree_max_and_entries k w).2.2.2
      rw [hw] at he
      rcases he with he | ⟨v, hv⟩
      · exact (hb1 he).elim
      · exact of_path v hv
  · by_cases hab : a ≤ b
    · exact ⟨a, c, ht, hab, (by omega)⟩
    · have hba : b < a := by omega
      have hca : c < a := by omega
      have hr : IsGenMarkovTriple k b a c :=
        ⟨ht.2.1, ht.1, ht.2.2.1, by linear_combination ht.2.2.2⟩
      obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 b a c hr hba hca
      have he := (tree_max_and_entries k w).2.2.1
      rw [hw] at he
      rcases he with he | ⟨v, hv⟩
      · exact (hb1 he).elim
      · exact of_path v hv

private theorem maximal_strict {k a b c : ℕ} (h : IsGenMarkovTriple k a b c)
    (hb : b ≠ 1) (ha : a ≤ b) (hc : c ≤ b) : a < b ∧ c < b := by
  constructor
  · apply lt_of_le_of_ne ha
    intro he
    have hp := h.pairwise_coprime.1
    rw [he, Nat.coprime_self] at hp
    exact hb hp
  · apply lt_of_le_of_ne hc
    intro he
    have hp := h.pairwise_coprime.2.1
    rw [he, Nat.coprime_self] at hp
    exact hb hp

/-- **Uniqueness criterion via the congruence $x^2 + kx + 1 \equiv 0 \pmod{b}$.** Let $k$ be a
natural number and let $b$ be a $k$-generalized Markov number with $b \ne 1$ and $b \ne k + 2$.
If the congruence $x^2 + kx + 1 \equiv 0 \pmod{b}$ has at most two solutions $x$ with
$0 \le x < b$, then $b$ is the maximum of a unique $k$-generalized Markov triple up to order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.5. -/
public theorem hasUniqueMaxGenMarkovTriple_of_congruenceCount_le_two {k b : ℕ}
    (hb : IsGenMarkovNumber k b) (hb1 : b ≠ 1) (hbk : b ≠ k + 2)
    (hcount : genMarkovCongruenceCount k b ≤ 2) : HasUniqueMaxGenMarkovTriple k b
    := by
  obtain ⟨a, c, ht, ha, hc⟩ := maximal_witness hb hb1
  obtain ⟨ha', hc'⟩ := maximal_strict ht hb1 ha hc
  obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a b c ht ha' hc'
  refine ⟨a, c, ht, ha, hc, ?_⟩
  intro a' c' ht' ha' hc'
  obtain ⟨ha'', hc''⟩ := maximal_strict ht' hb1 ha' hc'
  obtain ⟨v, hv, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a' b c' ht' ha'' hc''
  have hn : (genMarkovTree k v).2.1 = (genMarkovTree k w).2.1 := by rw [hv, hw]
  have hbk' : (genMarkovTree k w).2.1 ≠ k + 2 := by simpa only [hw] using hbk
  have hcount' : genMarkovCongruenceCount k (genMarkovTree k w).2.1 ≤ 2 := by
    simpa only [hw] using hcount
  rcases tree_same_max hn hbk' hcount' with he | he
  · rw [hv, hw] at he
    exact Or.inl ⟨congrArg (fun T : ℕ × ℕ × ℕ => T.1) he,
      congrArg (fun T : ℕ × ℕ × ℕ => T.2.2) he⟩
  · rw [hv, hw] at he
    exact Or.inr ⟨congrArg (fun T : ℕ × ℕ × ℕ => T.1) he,
      congrArg (fun T : ℕ × ℕ × ℕ => T.2.2) he⟩

end

end MetaMathlibExt
