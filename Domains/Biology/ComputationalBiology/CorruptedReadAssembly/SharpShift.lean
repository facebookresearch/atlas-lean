/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.EditWindows
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.RandomWords

/-!
# Overlapping windows of a uniform word

For a uniform word over an alphabet of at least two letters, two windows whose lengths lie in
`[ℓ, 2 ℓ]` and whose ends differ by at most `D` in total are at edit distance exactly the sum of
the differences of their ends (`SharpWindows ℓ D`), except for at most
`(n + 1)⁴ C(2 ℓ, J)² |α|ⁿ / 2^{ℓ + 1 - D}` words when `2 D ≤ J ≤ ℓ`. An edit script of smaller
cost between two shifted windows has at least `|u| + 1 - D` keep steps, none matching a position
with itself, and words satisfying such a family of chained letter equations are few. The
estimate is derived here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*}

-- Words satisfying `t` equations `x (E k) = x (L k)` with `E k < L k` and `L` injective.
open scoped Classical in
private theorem card_filter_forall_eq_le_of_lt [Fintype α] {n t : ℕ}
    (E L : Fin t → Fin n) (hEL : ∀ k, E k < L k) (hL : Function.Injective L) :
    (univ.filter fun x : Fin n → α => ∀ k, x (E k) = x (L k)).card ≤
      Fintype.card α ^ (n - t) := by
  classical
  set S : Finset (Fin n) := univ.image L with hS
  have hSc : S.card = t := by
    rw [hS, card_image_of_injective _ hL, card_univ, Fintype.card_fin]
  let F : (Fin n → α) → ({i // i ∈ Sᶜ} → α) := fun x i => x i
  have hinj : Set.InjOn F ↑(univ.filter fun x : Fin n → α => ∀ k, x (E k) = x (L k)) := by
    intro x hx x' hx' hF
    simp only [coe_filter, mem_univ, true_and] at hx hx'
    have key : ∀ y : ℕ, ∀ i : Fin n, i.val = y → x i = x' i := by
      intro y
      induction y using Nat.strong_induction_on with
      | _ y ih =>
        intro i hi
        by_cases hiS : i ∈ S
        · obtain ⟨k, -, rfl⟩ := mem_image.mp hiS
          rw [← hx k, ← hx' k]
          exact ih (E k).val (by rw [← hi]; exact hEL k) (E k) rfl
        · have := congrFun hF ⟨i, mem_compl.mpr hiS⟩
          simpa [F] using this
    funext i
    exact key i.val i rfl
  calc _ ≤ (univ : Finset ({i // i ∈ Sᶜ} → α)).card :=
        card_le_card_of_injOn F (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
    _ = Fintype.card α ^ (n - t) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin, hSc]

private theorem getElem?_extract_of_lt (X : List α) {p P i : ℕ} (hi : i < P - p) :
    (X.extract p P)[i]? = X[p + i]? := by
  simp [List.extract_eq_take_drop, hi, List.getElem?_drop]

-- **Coincidences of shifted windows.** If `p ≤ q ≤ P ≤ Q ≤ |X|` and the windows `X[p, P)` and
-- `X[q, Q)` are at edit distance less than `(q - p) + (Q - P)`, then some increasing family of
-- at least `P - p + 1 - ((q - p) + (Q - P))` pairs of positions `(p + i, q + j)` with
-- `p + i ≠ q + j` carries equal letters.
private theorem exists_coincidences [DecidableEq α] (X : List α) {p q P Q : ℕ} (hpq : p ≤ q)
    (hqP : q ≤ P) (hPQ : P ≤ Q) (hQ : Q ≤ X.length)
    (hlt : (editDistance (X.extract p P) (X.extract q Q)).ret.distance < (q - p) + (Q - P)) :
    ∃ ps : List (ℕ × ℕ), P - p + 1 - ((q - p) + (Q - P)) ≤ ps.length ∧
      (∀ pr ∈ ps, pr.1 < P - p ∧ pr.2 < Q - q ∧ X[p + pr.1]? = X[q + pr.2]? ∧
        p + pr.1 ≠ q + pr.2) ∧
      ps.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) := by
  have hu : (X.extract p P).length = P - p := length_extract_of_le (by omega) (by omega)
  have hv : (X.extract q Q).length = Q - q := length_extract_of_le (by omega) (by omega)
  obtain ⟨ps, h1, h2, h3⟩ := exists_keepPairs (X.extract p P) (X.extract q Q)
  rw [hu] at h1
  refine ⟨ps, by omega, fun pr hpr => ?_, h3⟩
  obtain ⟨a1, a2, a3, a4⟩ := h2 pr hpr
  rw [hu] at a1 a4
  rw [hv] at a2 a4
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [getElem?_extract_of_lt X a1, getElem?_extract_of_lt X a2] at a3
    exact a3
  · intro htriv
    simp only [Nat.dist] at a4
    omega

-- The nontrivial-coincidence event for a pair of `M`-subsets of window positions.
open scoped Classical in
private noncomputable def coincidenceEvent [Fintype α] (n p q M : ℕ) (IJ : Finset ℕ × Finset ℕ) :
    Finset (Fin n → α) :=
  if h1 : IJ.1.card = M then
    if h2 : IJ.2.card = M then
      if ∀ k, p + IJ.1.orderEmbOfFin h1 k ≠ q + IJ.2.orderEmbOfFin h2 k then
        univ.filter fun x : Fin n → α => ∀ k : Fin M,
          (List.ofFn x)[p + IJ.1.orderEmbOfFin h1 k]? =
            (List.ofFn x)[q + IJ.2.orderEmbOfFin h2 k]?
      else ∅
    else ∅
  else ∅

private theorem card_coincidenceEvent_le [Fintype α] {n p q P Q M : ℕ} (hP : P ≤ n) (hQ : Q ≤ n)
    {IJ : Finset ℕ × Finset ℕ} (hI : IJ.1 ⊆ range (P - p)) (hJ : IJ.2 ⊆ range (Q - q)) :
    (coincidenceEvent (α := α) n p q M IJ).card ≤ Fintype.card α ^ (n - M) := by
  classical
  unfold coincidenceEvent
  split_ifs with h1 h2 h3
  · obtain ⟨I, J⟩ := IJ
    simp only at h1 h2 h3 hI hJ ⊢
    have hIb : ∀ k, p + I.orderEmbOfFin h1 k < n := by
      intro k
      have := mem_range.mp (hI (I.orderEmbOfFin_mem h1 k))
      omega
    have hJb : ∀ k, q + J.orderEmbOfFin h2 k < n := by
      intro k
      have := mem_range.mp (hJ (J.orderEmbOfFin_mem h2 k))
      omega
    let E : Fin M → Fin n := fun k =>
      ⟨min (p + I.orderEmbOfFin h1 k) (q + J.orderEmbOfFin h2 k),
        lt_of_le_of_lt (min_le_left _ _) (hIb k)⟩
    let Lm : Fin M → Fin n := fun k =>
      ⟨max (p + I.orderEmbOfFin h1 k) (q + J.orderEmbOfFin h2 k), max_lt (hIb k) (hJb k)⟩
    have hEL : ∀ k, E k < Lm k := by
      intro k
      simp only [E, Lm, Fin.mk_lt_mk]
      have := h3 k
      omega
    have hLinj : Function.Injective Lm := by
      intro k k' hkk
      simp only [Lm, Fin.mk.injEq] at hkk
      by_contra hne
      have hmI := (I.orderEmbOfFin h1).strictMono
      have hmJ := (J.orderEmbOfFin h2).strictMono
      have h3k := h3 k
      have h3k' := h3 k'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have a1 := hmI hlt
        have a2 := hmJ hlt
        omega
      · have a1 := hmI hlt
        have a2 := hmJ hlt
        omega
    refine le_trans (card_le_card ?_) (card_filter_forall_eq_le_of_lt E Lm hEL hLinj)
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    intro k
    have hk := hx k
    rw [List.getElem?_ofFn, List.getElem?_ofFn] at hk
    simp only [hIb k, hJb k, ↓reduceDIte, Option.some.injEq] at hk
    simp only [E, Lm]
    rcases le_total (p + I.orderEmbOfFin h1 k) (q + J.orderEmbOfFin h2 k) with hle | hle
    · simp only [min_eq_left hle, max_eq_right hle]
      exact hk
    · simp only [min_eq_right hle, max_eq_left hle]
      exact hk.symm
  all_goals simp

-- **Shifted windows, one tuple.** For `p ≤ q ≤ P ≤ Q ≤ n`, the words whose windows `[p, P)`
-- and `[q, Q)` are at edit distance less than `(q - p) + (Q - P)` number at most
-- `C(P - p, M) C(Q - q, M) |α|^{n - M}` with `M = P - p + 1 - ((q - p) + (Q - P))`.
open scoped Classical in
private theorem card_filter_ed_lt_shift_le [Fintype α] [DecidableEq α] {n p q P Q : ℕ}
    (hpq : p ≤ q) (hqP : q ≤ P) (hPQ : P ≤ Q) (hQ : Q ≤ n) :
    (univ.filter fun x : Fin n → α =>
        (editDistance ((List.ofFn x).extract p P) ((List.ofFn x).extract q Q)).ret.distance <
          (q - p) + (Q - P)).card ≤
      (P - p).choose (P - p + 1 - ((q - p) + (Q - P))) *
        (Q - q).choose (P - p + 1 - ((q - p) + (Q - P))) *
        Fintype.card α ^ (n - (P - p + 1 - ((q - p) + (Q - P)))) := by
  set M := P - p + 1 - ((q - p) + (Q - P)) with hM
  let A := (range (P - p)).powersetCard M
  let B := (range (Q - q)).powersetCard M
  have hsub : (univ.filter fun x : Fin n → α =>
        (editDistance ((List.ofFn x).extract p P) ((List.ofFn x).extract q Q)).ret.distance <
          (q - p) + (Q - P)) ⊆ (A ×ˢ B).biUnion (coincidenceEvent n p q M) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨ps, hlen, hps, hpw⟩ := exists_coincidences (List.ofFn x) hpq hqP hPQ
      (by rw [List.length_ofFn]; exact hQ) hx
    set ps' := ps.take M with hps'
    have hlen' : ps'.length = M := by rw [hps', List.length_take]; omega
    have hmem : ∀ k : Fin M, ps'[k.val]'(by omega) ∈ ps := fun k =>
      List.mem_of_mem_take (List.getElem_mem _)
    have hpw' : ps'.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) :=
      hpw.sublist (List.take_sublist _ _)
    let f : Fin M → ℕ := fun k => (ps'[k.val]'(by omega)).1
    let g : Fin M → ℕ := fun k => (ps'[k.val]'(by omega)).2
    have hmono : ∀ k k' : Fin M, k < k' → f k < f k' ∧ g k < g k' := by
      intro k k' hkk
      exact List.pairwise_iff_getElem.mp hpw' k.val k'.val (by omega) (by omega) hkk
    have hf : StrictMono f := fun k k' hkk => (hmono k k' hkk).1
    have hg : StrictMono g := fun k k' hkk => (hmono k k' hkk).2
    set I := univ.image f with hIdef
    set J := univ.image g with hJdef
    have hIc : I.card = M := by
      rw [hIdef, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
    have hJc : J.card = M := by
      rw [hJdef, card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
    have hfI : f = I.orderEmbOfFin hIc :=
      orderEmbOfFin_unique hIc (fun k => mem_image_of_mem f (mem_univ k)) hf
    have hgJ : g = J.orderEmbOfFin hJc :=
      orderEmbOfFin_unique hJc (fun k => mem_image_of_mem g (mem_univ k)) hg
    simp only [mem_biUnion, mem_product]
    refine ⟨(I, J), ⟨?_, ?_⟩, ?_⟩
    · simp only [A, mem_powersetCard, hIc, and_true]
      intro i hi
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (hps _ (hmem k)).1
    · simp only [B, mem_powersetCard, hJc, and_true]
      intro j hj
      obtain ⟨k, -, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hps _ (hmem k)).2.1
    · unfold coincidenceEvent
      simp only [hIc, hJc, ↓reduceDIte]
      have hnt : ∀ k, p + I.orderEmbOfFin hIc k ≠ q + J.orderEmbOfFin hJc k := by
        intro k
        rw [← hfI, ← hgJ]
        exact (hps _ (hmem k)).2.2.2
      simp only [hnt, ne_eq, not_false_eq_true, implies_true, ↓reduceIte, mem_filter,
        mem_univ, true_and]
      intro k
      rw [← hfI, ← hgJ]
      exact (hps _ (hmem k)).2.2.1
  calc _ ≤ ((A ×ˢ B).biUnion (coincidenceEvent n p q M)).card := card_le_card hsub
    _ ≤ ∑ IJ ∈ A ×ˢ B, (coincidenceEvent (α := α) n p q M IJ).card := card_biUnion_le
    _ ≤ ∑ IJ ∈ A ×ˢ B, Fintype.card α ^ (n - M) := by
        apply sum_le_sum
        intro IJ hIJ
        obtain ⟨hI, hJ⟩ := mem_product.mp hIJ
        exact card_coincidenceEvent_le (P := P) (Q := Q) (by omega) hQ
          (mem_powersetCard.mp hI).1 (mem_powersetCard.mp hJ).1
    _ = _ := by
        rw [sum_const, smul_eq_mul, card_product]
        simp only [A, B, card_powersetCard, card_range]

-- Binomials increase up to the middle.
private theorem choose_le_choose_of_le_half {n r J : ℕ} (hrJ : r ≤ J) (hJ : J ≤ n / 2) :
    n.choose r ≤ n.choose J := by
  induction J, hrJ using Nat.le_induction with
  | base => exact le_refl _
  | succ J hrJ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

-- `C(N, J) ≤ (3K)^J` when `N ≤ K J`.
private theorem choose_le_three_mul_pow {N J K : ℕ} (hNJ : N ≤ K * J) :
    N.choose J ≤ (3 * K) ^ J := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ; simp
  have h1 : N.choose J * J.factorial ≤ N ^ J := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N J
  have h2 := pow_self_le_three_pow_mul_factorial J
  have h3 : N.choose J * J ^ J ≤ (3 * K) ^ J * J ^ J := by
    calc N.choose J * J ^ J ≤ N.choose J * (3 ^ J * J.factorial) := Nat.mul_le_mul_left _ h2
      _ = 3 ^ J * (N.choose J * J.factorial) := by ring
      _ ≤ 3 ^ J * N ^ J := Nat.mul_le_mul_left _ h1
      _ ≤ 3 ^ J * (K * J) ^ J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNJ J)
      _ = (3 * K) ^ J * J ^ J := by rw [mul_pow, mul_pow]; ring
  exact le_of_mul_le_mul_right h3 (pow_pos hJ J)

-- Windows of `X` whose lengths lie in `[ℓ, 2 ℓ]` and whose ends differ by at most `D` in total
-- are at edit distance exactly the sum of the differences of their ends.
private def SharpWindows [DecidableEq α] (ℓ D : ℕ) (X : List α) : Prop :=
  ∀ p P q Q : ℕ, p + ℓ ≤ P → P ≤ p + 2 * ℓ → q + ℓ ≤ Q → Q ≤ q + 2 * ℓ → P ≤ X.length →
    Q ≤ X.length → Nat.dist p q + Nat.dist P Q ≤ D →
    Nat.dist p q + Nat.dist P Q ≤ (editDistance (X.extract p P) (X.extract q Q)).ret.distance

-- The shifted case suffices.
private theorem sharpWindows_of_shift [DecidableEq α] {ℓ D : ℕ} {X : List α} (hD : D ≤ ℓ)
    (h : ∀ p q P Q : ℕ, p ≤ q → q ≤ P → P ≤ Q → Q ≤ X.length → p + ℓ ≤ P → P ≤ p + 2 * ℓ →
      q + ℓ ≤ Q → Q ≤ q + 2 * ℓ → (q - p) + (Q - P) ≤ D →
      (q - p) + (Q - P) ≤ (editDistance (X.extract p P) (X.extract q Q)).ret.distance) :
    SharpWindows ℓ D X := by
  intro p P q Q h1 h2 h3 h4 h5 h6 h7
  have hu : (X.extract p P).length = P - p := length_extract_of_le (by omega) h5
  have hv : (X.extract q Q).length = Q - q := length_extract_of_le (by omega) h6
  have l1 := length_le_length_add_editDistance (X.extract q Q) (X.extract p P)
  rw [editDistance_comm] at l1
  have l2 := length_le_length_add_editDistance (X.extract p P) (X.extract q Q)
  rw [hu, hv] at l1 l2
  simp only [Nat.dist] at h7 ⊢
  rcases le_total p q with hpq | hpq <;> rcases le_total P Q with hPQ | hPQ
  · have := h p q P Q hpq (by omega) hPQ h6 h1 h2 h3 h4 (by omega)
    omega
  · omega
  · omega
  · have := h q p Q P hpq (by omega) hPQ h5 h3 h4 h1 h2 (by omega)
    rw [editDistance_comm] at this
    omega

-- The per-tuple bound with an exponential factor.
open scoped Classical in
private theorem card_filter_ed_lt_shift_mul_le [Fintype α] [DecidableEq α] (h2 : 2 ≤ Fintype.card α)
    {n ℓ D J p q P Q : ℕ} (hpq : p ≤ q) (hqP : q ≤ P) (hPQ : P ≤ Q) (hQ : Q ≤ n)
    (h1 : p + ℓ ≤ P) (h1' : P ≤ p + 2 * ℓ) (h3' : Q ≤ q + 2 * ℓ)
    (hk : (q - p) + (Q - P) ≤ D) (hDJ : 2 * D ≤ J) (hJ : J ≤ ℓ) :
    (univ.filter fun x : Fin n → α =>
        (editDistance ((List.ofFn x).extract p P) ((List.ofFn x).extract q Q)).ret.distance <
          (q - p) + (Q - P)).card * 2 ^ (ℓ + 1 - D) ≤
      ((2 * ℓ).choose J) ^ 2 * Fintype.card α ^ n := by
  by_cases hk0 : (q - p) + (Q - P) = 0
  · have : (univ.filter fun x : Fin n → α =>
        (editDistance ((List.ofFn x).extract p P) ((List.ofFn x).extract q Q)).ret.distance <
          (q - p) + (Q - P)) = ∅ := by
      rw [hk0]
      simp
    rw [this, card_empty, zero_mul]
    exact Nat.zero_le _
  have base := card_filter_ed_lt_shift_le (α := α) (n := n) hpq hqP hPQ hQ
  set M := P - p + 1 - ((q - p) + (Q - P)) with hM
  have hMu : M ≤ P - p := by omega
  have hMn : M ≤ n := by omega
  have hc1 : (P - p).choose M ≤ (2 * ℓ).choose J := by
    rw [← Nat.choose_symm hMu]
    calc (P - p).choose (P - p - M) ≤ (2 * ℓ).choose (P - p - M) :=
          Nat.choose_le_choose _ (by omega)
      _ ≤ (2 * ℓ).choose J := choose_le_choose_of_le_half (by omega) (by omega)
  have hc2 : (Q - q).choose M ≤ (2 * ℓ).choose J := by
    rcases le_or_gt M (Q - q) with hMv | hMv
    · rw [← Nat.choose_symm hMv]
      calc (Q - q).choose (Q - q - M) ≤ (2 * ℓ).choose (Q - q - M) :=
            Nat.choose_le_choose _ (by omega)
        _ ≤ (2 * ℓ).choose J := choose_le_choose_of_le_half (by omega) (by omega)
    · rw [Nat.choose_eq_zero_of_lt hMv]
      exact Nat.zero_le _
  have hpow : Fintype.card α ^ (n - M) * 2 ^ (ℓ + 1 - D) ≤ Fintype.card α ^ n := by
    calc Fintype.card α ^ (n - M) * 2 ^ (ℓ + 1 - D)
        ≤ Fintype.card α ^ (n - M) * 2 ^ M :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ Fintype.card α ^ (n - M) * Fintype.card α ^ M :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 M)
      _ = Fintype.card α ^ n := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (P - p).choose M * (Q - q).choose M * Fintype.card α ^ (n - M) *
        2 ^ (ℓ + 1 - D) := Nat.mul_le_mul_right _ base
    _ = (P - p).choose M * (Q - q).choose M *
        (Fintype.card α ^ (n - M) * 2 ^ (ℓ + 1 - D)) := by ring
    _ ≤ (2 * ℓ).choose J * (2 * ℓ).choose J * Fintype.card α ^ n :=
        Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hpow
    _ = ((2 * ℓ).choose J) ^ 2 * Fintype.card α ^ n := by ring

-- **Sharp windows.** Over an alphabet of at least two letters, the words of length `n` failing
-- `SharpWindows ℓ D` number at most `(n + 1)^4 C(2ℓ, J)² |α|ⁿ / 2^{ℓ + 1 - D}` when `2 D ≤ J ≤ ℓ`.
open scoped Classical in
private theorem card_filter_not_sharpWindows_mul_le [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) {n ℓ D J : ℕ} (hDJ : 2 * D ≤ J) (hJ : J ≤ ℓ) :
    (univ.filter fun x : Fin n → α => ¬ SharpWindows ℓ D (List.ofFn x)).card *
      2 ^ (ℓ + 1 - D) ≤ (n + 1) ^ 4 * (((2 * ℓ).choose J) ^ 2 * Fintype.card α ^ n) := by
  let R := range (n + 1)
  let T := R ×ˢ R ×ˢ R ×ˢ R
  let F : ℕ × ℕ × ℕ × ℕ → Finset (Fin n → α) := fun t =>
    if t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ n ∧
        t.1 + ℓ ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.1 + 2 * ℓ ∧ t.2.1 + ℓ ≤ t.2.2.2 ∧
        t.2.2.2 ≤ t.2.1 + 2 * ℓ ∧ (t.2.1 - t.1) + (t.2.2.2 - t.2.2.1) ≤ D then
      univ.filter fun x : Fin n → α =>
        (editDistance ((List.ofFn x).extract t.1 t.2.2.1)
          ((List.ofFn x).extract t.2.1 t.2.2.2)).ret.distance <
          (t.2.1 - t.1) + (t.2.2.2 - t.2.2.1)
    else ∅
  have hsub : (univ.filter fun x : Fin n → α => ¬ SharpWindows ℓ D (List.ofFn x)) ⊆
      T.biUnion F := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have hD : D ≤ ℓ := by omega
    by_contra hnot
    apply hx
    apply sharpWindows_of_shift hD
    intro p q P Q hpq hqP hPQ hQ h1 h1' h3 h3' hk
    by_contra hlt
    rw [not_le] at hlt
    rw [List.length_ofFn] at hQ
    apply hnot
    simp only [mem_biUnion]
    refine ⟨(p, q, P, Q), ?_, ?_⟩
    · simp only [T, R, mem_product, mem_range]
      omega
    · simp only [F, hpq, hqP, hPQ, hQ, h1, h1', h3, h3', hk, and_self, ↓reduceIte, mem_filter,
        mem_univ, true_and]
      exact hlt
  have hF : ∀ t ∈ T,
      (F t).card * 2 ^ (ℓ + 1 - D) ≤ ((2 * ℓ).choose J) ^ 2 * Fintype.card α ^ n := by
    intro t _
    simp only [F]
    split_ifs with h
    · obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9⟩ := h
      exact card_filter_ed_lt_shift_mul_le h2 a1 a2 a3 a4 a5 a6 a8 a9 hDJ hJ
    · simp
  calc (univ.filter fun x : Fin n → α => ¬ SharpWindows ℓ D (List.ofFn x)).card *
        2 ^ (ℓ + 1 - D) ≤ (T.biUnion F).card * 2 ^ (ℓ + 1 - D) :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ t ∈ T, (F t).card) * 2 ^ (ℓ + 1 - D) := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ t ∈ T, (F t).card * 2 ^ (ℓ + 1 - D) := by rw [sum_mul]
    _ ≤ ∑ t ∈ T, ((2 * ℓ).choose J) ^ 2 * Fintype.card α ^ n := sum_le_sum hF
    _ = (n + 1) ^ 4 * (((2 * ℓ).choose J) ^ 2 * Fintype.card α ^ n) := by
        rw [sum_const, smul_eq_mul]
        simp only [T, R, card_product, card_range]
        ring

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
