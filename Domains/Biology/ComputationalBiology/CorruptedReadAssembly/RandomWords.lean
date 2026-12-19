/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.EditWindows

/-!
# Separated windows of a uniform word

For a uniform word over an alphabet of at least two letters, two disjoint windows of length `ℓ`
share a common sublist of length `t` for at most `C(ℓ, t)² |α|^{n - t}` of the words. Hence all
pairs of disjoint windows of length `m ≥ 16` are at edit distance more than `m / 16`, except for
at most a `n² 2^{-m/16}` fraction of the words. The bounds are derived here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*}

-- Non-overlapping windows of length `m` of `X` are at edit distance more than `s`.
private def Separated [DecidableEq α] (m s : ℕ) (X : List α) : Prop :=
  ∀ p q : ℕ, p + m ≤ q → q + m ≤ X.length →
    s < (editDistance (X.extract p (p + m)) (X.extract q (q + m))).ret.distance

-- Words satisfying `t` equations `x (φ k) = x (ψ k)` with `ψ` injective and disjoint from `φ`.
private theorem card_filter_forall_eq_le [Fintype α] [DecidableEq α] [Nonempty α] {n t : ℕ}
    (φ ψ : Fin t → Fin n) (hψ : Function.Injective ψ) (hdisj : ∀ k k', φ k ≠ ψ k') :
    (univ.filter fun x : Fin n → α => ∀ k, x (φ k) = x (ψ k)).card ≤
      Fintype.card α ^ (n - t) := by
  classical
  set S : Finset (Fin n) := univ.image ψ with hS
  have hSc : S.card = t := by
    rw [hS, card_image_of_injective _ hψ, card_univ, Fintype.card_fin]
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let F : (Fin n → α) → (Fin n → α) := fun x i => if i ∈ S then a₀ else x i
  have hinj : Set.InjOn F ↑(univ.filter fun x : Fin n → α => ∀ k, x (φ k) = x (ψ k)) := by
    intro x hx x' hx' hF
    simp only [coe_filter, mem_univ, true_and] at hx hx'
    funext i
    by_cases hi : i ∈ S
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      have hφ : φ k ∉ S := by
        intro h
        obtain ⟨k', -, hk'⟩ := mem_image.mp h
        exact hdisj k k' hk'.symm
      rw [← hx k, ← hx' k]
      have := congrFun hF (φ k)
      simpa [F, hφ] using this
    · have := congrFun hF i
      simpa [F, hi] using this
  have hmaps : Set.MapsTo F ↑(univ.filter fun x : Fin n → α => ∀ k, x (φ k) = x (ψ k))
      ↑(Fintype.piFinset fun i => if i ∈ S then ({a₀} : Finset α) else univ) := by
    intro x _
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ S <;> simp [F, hi]
  calc _ ≤ (Fintype.piFinset fun i => if i ∈ S then ({a₀} : Finset α) else univ).card :=
        card_le_card_of_injOn F hmaps hinj
    _ = Fintype.card α ^ (n - t) := by
        rw [Fintype.card_piFinset]
        simp only [apply_ite card, card_singleton, card_univ]
        rw [prod_ite, prod_const_one, one_mul, prod_const]
        congr 1
        have : (univ.filter fun i : Fin n => ¬ i ∈ S) = Sᶜ := by
          ext i
          simp
        rw [this, card_compl, Fintype.card_fin, hSc]

-- Letters of a window of `List.ofFn x`.
private theorem getElem_extract_ofFn {n : ℕ} (x : Fin n → α) {p ℓ i : ℕ} (hi : i < ℓ)
    (hpl : p + ℓ ≤ n) (h : i < ((List.ofFn x).extract p (p + ℓ)).length) :
    ((List.ofFn x).extract p (p + ℓ))[i] = x ⟨p + i, by omega⟩ := by
  simp [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop, List.getElem_ofFn]

private theorem length_extract_ofFn {n : ℕ} (x : Fin n → α) {p ℓ : ℕ} (hpl : p + ℓ ≤ n) :
    ((List.ofFn x).extract p (p + ℓ)).length = ℓ := by
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_ofFn]
  omega

private theorem get_extract_ofFn {n : ℕ} (x : Fin n → α) {p ℓ : ℕ} (hpl : p + ℓ ≤ n)
    (i : Fin ((List.ofFn x).extract p (p + ℓ)).length) :
    ((List.ofFn x).extract p (p + ℓ)).get i =
      x ⟨p + i, by have := i.isLt; have := length_extract_ofFn x hpl; omega⟩ := by
  have h1 := i.isLt
  have h2 := length_extract_ofFn x hpl
  rw [List.get_eq_getElem]
  exact getElem_extract_ofFn x (by omega) hpl _

-- Two disjoint windows of length `ℓ` share a sublist of length `t` for at most
-- `C(ℓ, t)² |α|^{n - t}` words.
open scoped Classical in
private theorem card_filter_exists_common_sublist_le [Fintype α] [Nonempty α]
    {n ℓ t p q : ℕ} (hpq : p + ℓ ≤ q) (hq : q + ℓ ≤ n) :
    (univ.filter fun x : Fin n → α => ∃ w : List α, w.length = t ∧
        w.Sublist ((List.ofFn x).extract p (p + ℓ)) ∧
        w.Sublist ((List.ofFn x).extract q (q + ℓ))).card ≤
      (ℓ.choose t) ^ 2 * Fintype.card α ^ (n - t) := by
  classical
  let P := (powersetCard t (univ : Finset (Fin ℓ))) ×ˢ (powersetCard t (univ : Finset (Fin ℓ)))
  let E : Finset (Fin ℓ) × Finset (Fin ℓ) → Finset (Fin n → α) := fun IJ =>
    if h : IJ.1.card = t ∧ IJ.2.card = t then
      univ.filter fun x : Fin n → α => ∀ k : Fin t,
        x ⟨p + IJ.1.orderEmbOfFin h.1 k, by have := (IJ.1.orderEmbOfFin h.1 k).isLt; omega⟩ =
        x ⟨q + IJ.2.orderEmbOfFin h.2 k, by have := (IJ.2.orderEmbOfFin h.2 k).isLt; omega⟩
    else ∅
  have hE : ∀ IJ ∈ P, (E IJ).card ≤ Fintype.card α ^ (n - t) := by
    intro IJ _
    simp only [E]
    split_ifs with h
    · have hψ : Function.Injective fun k : Fin t => (⟨q + IJ.2.orderEmbOfFin h.2 k, by
          have := (IJ.2.orderEmbOfFin h.2 k).isLt; omega⟩ : Fin n) := by
        intro k k' hkk
        simp only [Fin.mk.injEq, Nat.add_left_cancel_iff] at hkk
        exact (IJ.2.orderEmbOfFin h.2).injective (Fin.ext hkk)
      have hdisj : ∀ k k' : Fin t, (⟨p + IJ.1.orderEmbOfFin h.1 k, by
          have := (IJ.1.orderEmbOfFin h.1 k).isLt; omega⟩ : Fin n) ≠
          ⟨q + IJ.2.orderEmbOfFin h.2 k', by
            have := (IJ.2.orderEmbOfFin h.2 k').isLt; omega⟩ := by
        intro k k' hkk
        simp only [Fin.mk.injEq] at hkk
        have := (IJ.1.orderEmbOfFin h.1 k).isLt
        omega
      convert card_filter_forall_eq_le (α := α) _ _ hψ hdisj
    · simp
  have hsub : (univ.filter fun x : Fin n → α => ∃ w : List α, w.length = t ∧
        w.Sublist ((List.ofFn x).extract p (p + ℓ)) ∧
        w.Sublist ((List.ofFn x).extract q (q + ℓ))) ⊆ P.biUnion E := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨w, hw, h1, h2⟩ := hx
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h1
    obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h2
    have hu : ((List.ofFn x).extract p (p + ℓ)).length = ℓ := length_extract_ofFn x (by omega)
    have hv : ((List.ofFn x).extract q (q + ℓ)).length = ℓ := length_extract_ofFn x hq
    let f' : Fin t ↪o Fin ℓ := ((Fin.castOrderIso hw.symm).toOrderEmbedding.trans f).trans
      (Fin.castOrderIso hu).toOrderEmbedding
    let g' : Fin t ↪o Fin ℓ := ((Fin.castOrderIso hw.symm).toOrderEmbedding.trans g).trans
      (Fin.castOrderIso hv).toOrderEmbedding
    let I := univ.map f'.toEmbedding
    let J := univ.map g'.toEmbedding
    have hIc : I.card = t := by simp [I]
    have hJc : J.card = t := by simp [J]
    have hfI : f' = I.orderEmbOfFin hIc :=
      orderEmbOfFin_unique' hIc (fun k => by simp [I])
    have hgJ : g' = J.orderEmbOfFin hJc :=
      orderEmbOfFin_unique' hJc (fun k => by simp [J])
    simp only [mem_biUnion]
    refine ⟨(I, J), by simp [P, mem_powersetCard, hIc, hJc], ?_⟩
    simp only [E, hIc, hJc, and_self, ↓reduceDIte, mem_filter, mem_univ, true_and]
    intro k
    have e1 := hf ((Fin.castOrderIso hw.symm) k)
    have e2 := hg ((Fin.castOrderIso hw.symm) k)
    rw [e2, get_extract_ofFn x hq, get_extract_ofFn x (by omega)] at e1
    have hfk : ((I.orderEmbOfFin hIc k : Fin ℓ) : ℕ) = (f ((Fin.castOrderIso hw.symm) k) : ℕ) := by
      rw [← hfI]; rfl
    have hgk : ((J.orderEmbOfFin hJc k : Fin ℓ) : ℕ) = (g ((Fin.castOrderIso hw.symm) k) : ℕ) := by
      rw [← hgJ]; rfl
    have ex1 : (⟨p + I.orderEmbOfFin hIc k, by
        have := (I.orderEmbOfFin hIc k).isLt; omega⟩ : Fin n) =
        ⟨p + f ((Fin.castOrderIso hw.symm) k), by
          have := (f ((Fin.castOrderIso hw.symm) k)).isLt; omega⟩ := Fin.ext (by simp [hfk])
    have ex2 : (⟨q + J.orderEmbOfFin hJc k, by
        have := (J.orderEmbOfFin hJc k).isLt; omega⟩ : Fin n) =
        ⟨q + g ((Fin.castOrderIso hw.symm) k), by
          have := (g ((Fin.castOrderIso hw.symm) k)).isLt; omega⟩ := Fin.ext (by simp [hgk])
    rw [ex1, ex2]
    exact e1.symm
  calc _ ≤ (P.biUnion E).card := card_le_card hsub
    _ ≤ ∑ IJ ∈ P, (E IJ).card := card_biUnion_le
    _ ≤ ∑ IJ ∈ P, Fintype.card α ^ (n - t) := sum_le_sum hE
    _ = P.card * Fintype.card α ^ (n - t) := by rw [sum_const, smul_eq_mul]
    _ = (ℓ.choose t) ^ 2 * Fintype.card α ^ (n - t) := by
        simp only [P, card_product, card_powersetCard, card_univ, Fintype.card_fin, sq]

-- `j^j ≤ 3^j j!`, from `j^j / j! ≤ e^j` and `e < 3`.
private theorem pow_self_le_three_pow_mul_factorial (j : ℕ) : j ^ j ≤ 3 ^ j * j.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (j : ℝ)) (Nat.cast_nonneg j) j
  have he : Real.exp (j : ℝ) ≤ (3 : ℝ) ^ j := by
    have e1 : Real.exp (j : ℝ) = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
    rw [e1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) j
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_iff₀ hf] at h
  have : (j : ℝ) ^ j ≤ 3 ^ j * j.factorial :=
    h.trans (mul_le_mul_of_nonneg_right he hf.le)
  exact_mod_cast this

-- `C(m, ⌊m/16⌋)² ≤ 2^{m - 2 ⌊m/16⌋}` for `m ≥ 16`.
private theorem choose_div_sixteen_sq_le {m : ℕ} (hm : 16 ≤ m) :
    (m.choose (m / 16)) ^ 2 ≤ 2 ^ (m - 2 * (m / 16)) := by
  set j := m / 16 with hj
  have hj1 : 1 ≤ j := by omega
  have hmj : m ≤ 31 * j := by omega
  have hjm : 16 * j ≤ m := by omega
  have h1 : m.choose j * j.factorial ≤ m ^ j := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m j
  have h2 := pow_self_le_three_pow_mul_factorial j
  have h3 : m.choose j * j ^ j ≤ 93 ^ j * j ^ j := by
    calc m.choose j * j ^ j ≤ m.choose j * (3 ^ j * j.factorial) := Nat.mul_le_mul_left _ h2
      _ = 3 ^ j * (m.choose j * j.factorial) := by ring
      _ ≤ 3 ^ j * m ^ j := Nat.mul_le_mul_left _ h1
      _ = (3 * m) ^ j := by rw [mul_pow]
      _ ≤ (93 * j) ^ j := Nat.pow_le_pow_left (by omega) j
      _ = 93 ^ j * j ^ j := by rw [mul_pow]
  have hjj : 0 < j ^ j := pow_pos (by omega) j
  have h4 : m.choose j ≤ 93 ^ j := le_of_mul_le_mul_right h3 hjj
  calc (m.choose j) ^ 2 ≤ (93 ^ j) ^ 2 := Nat.pow_le_pow_left h4 2
    _ = 8649 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ 16384 ^ j := Nat.pow_le_pow_left (by norm_num) j
    _ = 2 ^ (14 * j) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (m - 2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)

-- **Separated windows.** Over an alphabet of at least two letters, all pairs of disjoint
-- windows of length `m ≥ 16` of a word of length `n` are at edit distance more than `m / 16`,
-- except for at most `n² |α|ⁿ / 2^{m/16}` words.
open scoped Classical in
private theorem card_filter_not_separated_mul_le [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) {n m : ℕ} (hm : 16 ≤ m) :
    (univ.filter fun x : Fin n → α => ¬ Separated m (m / 16) (List.ofFn x)).card *
      2 ^ (m / 16) ≤ n ^ 2 * Fintype.card α ^ n := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set j := m / 16 with hj
  set t := m - j with ht
  let Q : ℕ × ℕ → Finset (Fin n → α) := fun pq =>
    if pq.1 + m ≤ pq.2 ∧ pq.2 + m ≤ n then
      univ.filter fun x : Fin n → α => ∃ w : List α, w.length = t ∧
        w.Sublist ((List.ofFn x).extract pq.1 (pq.1 + m)) ∧
        w.Sublist ((List.ofFn x).extract pq.2 (pq.2 + m))
    else ∅
  have hsub : (univ.filter fun x : Fin n → α => ¬ Separated m j (List.ofFn x)) ⊆
      (range n ×ˢ range n).biUnion Q := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, Separated, not_forall, not_lt] at hx
    obtain ⟨p, q, hpq, hq, hed⟩ := hx
    rw [List.length_ofFn] at hq
    simp only [mem_biUnion, mem_product, mem_range]
    refine ⟨(p, q), ⟨by omega, by omega⟩, ?_⟩
    simp only [Q, hpq, hq, and_self, ↓reduceIte, mem_filter, mem_univ, true_and]
    obtain ⟨w, hw1, hw2, hw3⟩ := exists_common_sublist ((List.ofFn x).extract p (p + m))
      ((List.ofFn x).extract q (q + m))
    rw [length_extract_ofFn x (by omega)] at hw3
    refine ⟨w.take t, ?_, (List.take_sublist _ _).trans hw1, (List.take_sublist _ _).trans hw2⟩
    simp only [List.length_take]
    omega
  rcases le_or_gt m n with hmn | hmn
  · have hQ : ∀ pq ∈ range n ×ˢ range n,
        (Q pq).card ≤ (m.choose t) ^ 2 * Fintype.card α ^ (n - t) := by
      intro pq _
      simp only [Q]
      split_ifs with h
      · exact card_filter_exists_common_sublist_le h.1 h.2
      · simp
    have hct : m.choose t = m.choose j := by rw [ht, Nat.choose_symm (by omega)]
    have hbin := choose_div_sixteen_sq_le hm
    rw [← hj] at hbin
    have hkey : (m.choose t) ^ 2 * 2 ^ j * Fintype.card α ^ (n - t) ≤ Fintype.card α ^ n := by
      rw [hct]
      calc (m.choose j) ^ 2 * 2 ^ j * Fintype.card α ^ (n - t)
          ≤ 2 ^ (m - 2 * j) * 2 ^ j * Fintype.card α ^ (n - t) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbin)
        _ = 2 ^ t * Fintype.card α ^ (n - t) := by
            rw [← pow_add]; congr 2; omega
        _ ≤ Fintype.card α ^ t * Fintype.card α ^ (n - t) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 t)
        _ = Fintype.card α ^ n := by rw [← pow_add]; congr 1; omega
    calc (univ.filter fun x : Fin n → α => ¬ Separated m j (List.ofFn x)).card * 2 ^ j
        ≤ ((range n ×ˢ range n).biUnion Q).card * 2 ^ j :=
          Nat.mul_le_mul_right _ (card_le_card hsub)
      _ ≤ (∑ pq ∈ range n ×ˢ range n, (Q pq).card) * 2 ^ j :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ (∑ pq ∈ range n ×ˢ range n, (m.choose t) ^ 2 * Fintype.card α ^ (n - t)) * 2 ^ j :=
          Nat.mul_le_mul_right _ (sum_le_sum hQ)
      _ = n ^ 2 * ((m.choose t) ^ 2 * 2 ^ j * Fintype.card α ^ (n - t)) := by
          rw [sum_const, smul_eq_mul, card_product, card_range]; ring
      _ ≤ n ^ 2 * Fintype.card α ^ n := Nat.mul_le_mul_left _ hkey
  · have hQ : ∀ pq, Q pq = ∅ := by
      intro pq
      simp only [Q]
      split_ifs with h
      · omega
      · rfl
    have : (univ.filter fun x : Fin n → α => ¬ Separated m j (List.ofFn x)) = ∅ := by
      refine Finset.subset_empty.mp (hsub.trans ?_)
      intro x hx
      simp only [mem_biUnion, hQ, notMem_empty, and_false, exists_false] at hx
    rw [this, card_empty, zero_mul]
    exact Nat.zero_le _

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
