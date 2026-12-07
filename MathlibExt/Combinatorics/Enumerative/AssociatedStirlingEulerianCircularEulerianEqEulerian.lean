/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian

/-!
# Circular Eulerian numbers are shifted Eulerian numbers

The `0`-associated Stirling Eulerian numbers count all permutations by excedances.
Inserting a new smallest point into a permutation either fixes it or splices it into
a cycle; tracking excedances through this insertion gives matching recurrences for
circular and ordinary Eulerian numbers, hence the shift identity and its polynomial form.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 5 (`jis-2025-25.5.7-thm-5`).
-/

namespace MetaMathlibExt

open Polynomial

private theorem isRAssociated_zero (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsRAssociatedCyclePerm 0 n σ := by
  unfold IsRAssociatedCyclePerm
  refine ⟨fun _ _ => zero_lt_one, fun m hm => ?_⟩
  have hmem : m ∈ σ.cycleType := Multiset.mem_toFinset.mp hm
  have h2 := Equiv.Perm.two_le_of_mem_cycleType hmem
  omega

private theorem rAssociated_zero_eq_card (n m : ℕ) :
    rAssociatedStirlingEulerian 0 n m =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => excedanceCount n σ = m)).card := by
  unfold rAssociatedStirlingEulerian
  rw [Finset.filter_true_of_mem (fun σ _ => isRAssociated_zero n σ)]

private theorem excedanceCount_le (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    excedanceCount n σ ≤ n := by
  have h := Finset.card_filter_le Finset.univ (fun i : Fin n => i < σ i)
  simpa [excedanceCount] using h

private theorem excedanceCount_lt_of_pos (n : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    excedanceCount n σ < n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set t : Fin (k + 1) := Fin.last k with ht
  have hnot : ¬ t < σ t := by
    intro hcon
    have h1 : t.val < (σ t).val := hcon
    have h2 := (σ t).isLt
    simp [ht] at h1
    omega
  have hsub : Finset.univ.filter (fun i : Fin (k + 1) => i < σ i) ⊂ Finset.univ := by
    refine ⟨Finset.filter_subset _ _, fun hsup => ?_⟩
    have htmem : t ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < σ i) :=
      hsup (Finset.mem_univ t)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htmem
    exact hnot htmem
  have h := Finset.card_lt_card hsub
  simpa [excedanceCount] using h

private theorem cycleQuotientCount_pos_of_pos (n : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    0 < cycleQuotientCount σ := by
  rw [cycleQuotientCount]
  let _ : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    ⟨Quotient.mk _ ⟨0, hn⟩⟩
  exact Nat.card_pos

private theorem circular_iff_cycleQuotientCount_eq_one (n : ℕ) (σ : Equiv.Perm (Fin n))
    (hn : 0 < n) :
    (∀ i j : Fin n, σ.SameCycle i j) ↔ cycleQuotientCount σ = 1 := by
  rw [cycleQuotientCount, Nat.card_eq_one_iff_unique]
  constructor
  · intro hall
    refine ⟨?_, ⟨Quotient.mk _ ⟨0, hn⟩⟩⟩
    refine ⟨?_⟩
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    exact Quotient.sound (hall x y)
  · rintro ⟨hsub, -⟩ i j
    have h : (Quotient.mk _ i : Quotient (Equiv.Perm.SameCycle.setoid σ)) =
        Quotient.mk _ j := @Subsingleton.elim _ hsub _ _
    exact Quotient.exact h

private theorem circular_symm_succ (n : ℕ) (q : Fin n) (e : Equiv.Perm (Fin n))
    (hn : 0 < n) :
    (∀ i j : Fin (n + 1), (Equiv.Perm.decomposeFin.symm (q.succ, e)).SameCycle i j) ↔
      (∀ i j : Fin n, e.SameCycle i j) := by
  rw [circular_iff_cycleQuotientCount_eq_one (n + 1) _ (by omega),
    circular_iff_cycleQuotientCount_eq_one n e hn, cycleQuotientCount_decomposeFin_succ]

private theorem not_circular_symm_zero (n : ℕ) (e : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ¬ (∀ i j : Fin (n + 1), (Equiv.Perm.decomposeFin.symm (0, e)).SameCycle i j) := by
  intro hall
  have h1 :=
    (circular_iff_cycleQuotientCount_eq_one (n + 1) _ (by omega)).mp hall
  rw [cycleQuotientCount_decomposeFin_zero] at h1
  have hpos := cycleQuotientCount_pos_of_pos n e hn
  omega

private theorem excedanceCount_symm_zero (n : ℕ) (e : Equiv.Perm (Fin n)) :
    excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (0, e)) = excedanceCount n e := by
  simp only [excedanceCount_eq_sum, Fin.sum_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, lt_self_iff_false, ite_false, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
    Fin.succ_lt_succ_iff]

private theorem symm_succ_apply (n : ℕ) (q : Fin n) (e : Equiv.Perm (Fin n)) (x : Fin n) :
    Equiv.Perm.decomposeFin.symm (q.succ, e) x.succ =
      if e x = q then 0 else (e x).succ := by
  rw [Equiv.Perm.decomposeFin_symm_apply_succ]
  by_cases h : e x = q
  · rw [ite_eq_left h]
    have hsucc : (e x).succ = q.succ := by rw [h]
    rw [hsucc, Equiv.swap_apply_right]
  · rw [ite_eq_right h]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      ((Fin.succ_injective n).ne h)

private theorem excedanceCount_symm_succ (n : ℕ) (q : Fin n) (e : Equiv.Perm (Fin n)) :
    excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) =
      excedanceCount n e + (if e.symm q < q then 0 else 1) := by
  simp only [excedanceCount_eq_sum, Fin.sum_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (q.succ, e) with hσ
  have h0 : (0 : Fin (n + 1)) < q.succ := Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero q)
  rw [ite_eq_left h0]
  have hei : e (e.symm q) = q := Equiv.apply_symm_apply e q
  have hneg : ¬ (e.symm q).succ < (0 : Fin (n + 1)) := not_lt_of_ge (Fin.zero_le _)
  have hf0 : (if (e.symm q).succ < σ (e.symm q).succ then (1 : ℕ) else 0) = 0 := by
    rw [hσ, symm_succ_apply, ite_eq_left hei, ite_eq_right hneg]
  have hfg : ∀ x : Fin n, x ≠ e.symm q →
      (if x.succ < σ x.succ then (1 : ℕ) else 0) = (if x < e x then 1 else 0) := by
    intro x hx
    have hex : e x ≠ q := by
      intro heq
      apply hx
      have hxx : e.symm (e x) = e.symm q := by rw [heq]
      rw [Equiv.symm_apply_apply] at hxx
      exact hxx
    rw [hσ, symm_succ_apply, ite_eq_right hex]
    simp only [Fin.succ_lt_succ_iff]
  have hsum_f : (∑ x : Fin n, (if x.succ < σ x.succ then (1 : ℕ) else 0)) =
      ∑ x ∈ Finset.univ.erase (e.symm q),
        (if x.succ < σ x.succ then (1 : ℕ) else 0) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun x : Fin n => (if x.succ < σ x.succ then (1 : ℕ) else 0))
      (Finset.mem_univ (e.symm q))
    beta_reduce at h
    rw [hf0, zero_add] at h
    exact h.symm
  have hsum_fg : (∑ x ∈ Finset.univ.erase (e.symm q),
        (if x.succ < σ x.succ then (1 : ℕ) else 0)) =
      ∑ x ∈ Finset.univ.erase (e.symm q), (if x < e x then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hfg x (Finset.ne_of_mem_erase hx)
  have hsum_g : (∑ x ∈ Finset.univ.erase (e.symm q), (if x < e x then (1 : ℕ) else 0)) =
      (∑ x : Fin n, (if x < e x then (1 : ℕ) else 0)) - (if e.symm q < q then 1 else 0) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun x : Fin n => (if x < e x then (1 : ℕ) else 0)) (Finset.mem_univ (e.symm q))
    beta_reduce at h
    have hgi : (if e.symm q < e (e.symm q) then (1 : ℕ) else 0) =
        (if e.symm q < q then 1 else 0) := by rw [hei]
    rw [hgi] at h
    omega
  rw [hsum_f, hsum_fg, hsum_g]
  have hge : (∑ x : Fin n, (if x < e x then (1 : ℕ) else 0)) = excedanceCount n e := by
    rw [excedanceCount_eq_sum]
  rw [hge]
  by_cases hc : e.symm q < q <;> simp only [hc, ite_true, ite_false]
  · have hgi1 : (if e.symm q < e (e.symm q) then (1 : ℕ) else 0) = 1 := by
      rw [hei, ite_eq_left hc]
    have hle := Finset.single_le_sum (fun x _ => Nat.zero_le _)
      (Finset.mem_univ (e.symm q))
      (f := fun x : Fin n => (if x < e x then (1 : ℕ) else 0))
    rw [hgi1] at hle
    omega
  · omega

private theorem card_preimage_excedance (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun q : Fin n => e.symm q < q)).card = excedanceCount n e := by
  unfold excedanceCount
  refine Finset.card_bij (fun q _ => e.symm q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [Equiv.apply_symm_apply]
    exact hq
  · intro a _ b _ hab
    have hcon := congrArg (⇑e) hab
    simp only [Equiv.apply_symm_apply] at hcon
    exact hcon
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact hi
    · exact Equiv.symm_apply_apply e i

private theorem card_qfiber (n : ℕ) (e : Equiv.Perm (Fin n)) (M : ℕ) :
    (Finset.univ.filter (fun q : Fin n =>
      excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M)).card =
      (if excedanceCount n e + 1 = M then n - excedanceCount n e else 0) +
      (if excedanceCount n e = M then excedanceCount n e else 0) := by
  have hexc : ∀ q : Fin n, excedanceCount (n + 1)
      (Equiv.Perm.decomposeFin.symm (q.succ, e)) =
      excedanceCount n e + (if e.symm q < q then 0 else 1) :=
    fun q => excedanceCount_symm_succ n q e
  by_cases hjM : excedanceCount n e = M
  · by_cases hj1M : excedanceCount n e + 1 = M
    · omega
    · have hset : Finset.univ.filter (fun q : Fin n =>
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M) =
          Finset.univ.filter (fun q : Fin n => e.symm q < q) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hexc q]
        by_cases hq : e.symm q < q
        · simp [hq, hjM]
        · simp [hq, hj1M]
      rw [hset, card_preimage_excedance]
      simp only [ite_eq_right hj1M, ite_eq_left hjM, zero_add]
  · by_cases hj1M : excedanceCount n e + 1 = M
    · have hset : Finset.univ.filter (fun q : Fin n =>
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M) =
          Finset.univ.filter (fun q : Fin n => ¬ e.symm q < q) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hexc q]
        by_cases hq : e.symm q < q
        · simp [hq, hjM]
        · simp [hq, hj1M]
      rw [hset]
      have hcard : (Finset.univ.filter (fun q : Fin n => ¬ e.symm q < q)).card =
          n - excedanceCount n e := by
        rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ,
          card_preimage_excedance, Finset.card_univ, Fintype.card_fin]
      rw [hcard, ite_eq_left hj1M, ite_eq_right hjM, add_zero]
    · have hset : Finset.univ.filter (fun q : Fin n =>
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M) =
          ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        rw [hexc q]
        by_cases hq : e.symm q < q
        · simp [hq, hjM]
        · simp [hq, hj1M]
      rw [hset]
      simp only [Finset.card_empty, ite_eq_right hj1M, ite_eq_right hjM, add_zero]

private theorem card_succ_fiber (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P]
    (M : ℕ) (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun qe : Fin n × Equiv.Perm (Fin n) =>
        P qe.2 ∧ excedanceCount (n + 1)
          (Equiv.Perm.decomposeFin.symm (qe.1.succ, qe.2)) = M)).card =
      (n + 1 - M) * (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = M - 1)).card +
      M * (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = M)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  dsimp only
  have hinner : ∀ e : Equiv.Perm (Fin n),
      (∑ q ∈ (Finset.univ : Finset (Fin n)), (if P e ∧ excedanceCount (n + 1)
        (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M then (1 : ℕ) else 0)) =
      (if P e then (if excedanceCount n e + 1 = M then n - excedanceCount n e else 0) +
        (if excedanceCount n e = M then excedanceCount n e else 0) else 0) := by
    intro e
    by_cases hP : P e
    · simp only [hP, true_and, ite_true]
      simp only [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      exact card_qfiber n e M
    · simp only [hP, false_and, ite_false, Finset.sum_const_zero]
  simp only [hinner, ← Finset.sum_filter]
  have hmaps : ∀ e ∈ Finset.univ.filter P, excedanceCount n e ∈ Finset.range (n + 1) := by
    intro e _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (excedanceCount_le n e)
  simp only [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ j : ℕ, (∑ e ∈ (Finset.univ.filter P).filter
        (fun e : Equiv.Perm (Fin n) => excedanceCount n e = j),
        ((if excedanceCount n e + 1 = M then n - excedanceCount n e else 0) +
        (if excedanceCount n e = M then excedanceCount n e else 0))) =
      (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = j)).card *
        ((if j + 1 = M then n - j else 0) + (if j = M then j else 0)) := by
    intro j
    simp only [Finset.filter_filter]
    have hterm : ∀ e ∈ Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = j),
        ((if excedanceCount n e + 1 = M then n - excedanceCount n e else 0) +
        (if excedanceCount n e = M then excedanceCount n e else 0)) =
        ((if j + 1 = M then n - j else 0) + (if j = M then j else 0)) := by
      intro e he
      have h2 : excedanceCount n e = j := (Finset.mem_filter.mp he).2.2
      rw [h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.nsmul_eq_mul]
  simp only [hfib]
  have hsplit : ∀ j : ℕ, (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = j)).card *
        ((if j + 1 = M then n - j else 0) + (if j = M then j else 0)) =
      (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = j)).card *
        (if j + 1 = M then n - j else 0) +
      (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = j)).card *
        (if j = M then j else 0) := by
    intro j
    rw [mul_add]
  simp only [hsplit, Finset.sum_add_distrib]
  have hA : (∑ j ∈ Finset.range (n + 1), (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = j)).card *
        (if j + 1 = M then n - j else 0)) =
      (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = M - 1)).card *
        (if M - 1 + 1 = M then n - (M - 1) else 0) := by
    apply Finset.sum_eq_single (M - 1)
    · intro j _ hjne
      have hne : j + 1 ≠ M := by omega
      rw [ite_eq_right hne, mul_zero]
    · intro hcon
      exfalso
      simp only [Finset.mem_range] at hcon
      omega
  have hB : (∑ j ∈ Finset.range (n + 1), (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = j)).card *
        (if j = M then j else 0)) =
      (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => P e ∧ excedanceCount n e = M)).card *
        (if M = M then M else 0) := by
    apply Finset.sum_eq_single M
    · intro j _ hjne
      rw [ite_eq_right hjne, mul_zero]
    · intro hcon
      exfalso
      simp only [Finset.mem_range] at hcon
      omega
  rw [hA, hB]
  have hM1' : M - 1 + 1 = M := by omega
  have hMM : M = M := rfl
  rw [ite_eq_left hM1', ite_eq_left hMM]
  have he : n - (M - 1) = n + 1 - M := by omega
  rw [he, mul_comm _ (n + 1 - M), mul_comm _ M]

private theorem rAssociated_zero_succ (n M : ℕ) (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    rAssociatedStirlingEulerian 0 (n + 1) M =
      (n + 1 - M) * rAssociatedStirlingEulerian 0 n (M - 1) +
      (M + 1) * rAssociatedStirlingEulerian 0 n M := by
  simp only [rAssociated_zero_eq_card]
  have hreindex : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (n + 1)) => excedanceCount (n + 1) σ = M)).card =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm pe) = M)).card := by
    apply Finset.card_bij (fun σ _ => Equiv.Perm.decomposeFin σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
        true_and] at hσ ⊢
      rw [Equiv.symm_apply_apply]
      exact hσ
    · intro a _ b _ hab
      have hcon := congrArg (⇑(Equiv.Perm.decomposeFin.symm)) hab
      simp only [Equiv.symm_apply_apply] at hcon
      exact hcon
    · intro pe hpe
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
        true_and] at hpe
      refine ⟨Equiv.Perm.decomposeFin.symm pe, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpe
      · exact Equiv.apply_symm_apply _ _
  rw [hreindex]
  have hprod : ((Finset.univ ×ˢ Finset.univ).filter
        (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm pe) = M)).card =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))),
        ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (if excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (p, e)) = M then
            (1 : ℕ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hprod, Fin.sum_univ_succ]
  have hzero : (∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (if excedanceCount (n + 1)
          (Equiv.Perm.decomposeFin.symm (0, e)) = M then (1 : ℕ) else 0)) =
      (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => excedanceCount n e = M)).card := by
    have hcongr : ∀ e : Equiv.Perm (Fin n),
        (if excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (0, e)) = M then
          (1 : ℕ) else 0) = (if excedanceCount n e = M then 1 else 0) := by
      intro e
      simp only [excedanceCount_symm_zero]
    simp only [hcongr, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  have hsucc : (∑ q ∈ (Finset.univ : Finset (Fin n)),
        ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (if excedanceCount (n + 1)
            (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M then (1 : ℕ) else 0)) =
      (n + 1 - M) * (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => excedanceCount n e = M - 1)).card +
      M * (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => excedanceCount n e = M)).card := by
    have h := card_succ_fiber n (fun _ => True) M hM1 hMn
    simp only [true_and] at h
    have hb : (∑ q ∈ (Finset.univ : Finset (Fin n)),
          ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
            (if excedanceCount (n + 1)
              (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M then (1 : ℕ) else 0)) =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun qe : Fin n × Equiv.Perm (Fin n) =>
            excedanceCount (n + 1)
              (Equiv.Perm.decomposeFin.symm (qe.1.succ, qe.2)) = M)).card := by
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    rw [hb, h]
  rw [hzero, hsucc]
  have hadd : ∀ X : ℕ, (M + 1) * X = M * X + X := fun X => by rw [add_mul, one_mul]
  rw [hadd]
  ac_rfl

private theorem circularEulerian_eq_card (n m : ℕ) (hn : 0 < n) :
    circularEulerian n m = (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) =>
        (∀ i j : Fin n, σ.SameCycle i j) ∧ excedanceCount n σ = m)).card := by
  unfold circularEulerian
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨h.1.2, h.2⟩
  · intro h
    exact ⟨⟨hn, h.1⟩, h.2⟩

private theorem circularEulerian_succ (n M : ℕ) (hn : 0 < n) (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    circularEulerian (n + 1) M =
      (n + 1 - M) * circularEulerian n (M - 1) + M * circularEulerian n M := by
  rw [circularEulerian_eq_card (n + 1) M (by omega),
    circularEulerian_eq_card n (M - 1) hn, circularEulerian_eq_card n M hn]
  have hreindex : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (n + 1)) =>
          (∀ i j : Fin (n + 1), σ.SameCycle i j) ∧ excedanceCount (n + 1) σ = M)).card =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
          (∀ i j : Fin (n + 1), (Equiv.Perm.decomposeFin.symm pe).SameCycle i j) ∧
            excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm pe) = M)).card := by
    apply Finset.card_bij (fun σ _ => Equiv.Perm.decomposeFin σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
        true_and] at hσ ⊢
      obtain ⟨hcirc, hexc⟩ := hσ
      rw [Equiv.symm_apply_apply]
      exact ⟨hcirc, hexc⟩
    · intro a _ b _ hab
      have hcon := congrArg (⇑(Equiv.Perm.decomposeFin.symm)) hab
      simp only [Equiv.symm_apply_apply] at hcon
      exact hcon
    · intro pe hpe
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
        true_and] at hpe
      refine ⟨Equiv.Perm.decomposeFin.symm pe, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpe
      · exact Equiv.apply_symm_apply _ _
  rw [hreindex]
  have hprod : ((Finset.univ ×ˢ Finset.univ).filter
        (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
          (∀ i j : Fin (n + 1), (Equiv.Perm.decomposeFin.symm pe).SameCycle i j) ∧
            excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm pe) = M)).card =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))),
        ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (if (∀ i j : Fin (n + 1),
            (Equiv.Perm.decomposeFin.symm (p, e)).SameCycle i j) ∧
            excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (p, e)) = M then
            (1 : ℕ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hprod, Fin.sum_univ_succ]
  have hzero : (∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (if (∀ i j : Fin (n + 1), (Equiv.Perm.decomposeFin.symm (0, e)).SameCycle i j) ∧
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (0, e)) = M then
          (1 : ℕ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    intro h
    exact not_circular_symm_zero n e hn h.1
  have hsucc : (∑ q ∈ (Finset.univ : Finset (Fin n)),
        ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (if (∀ i j : Fin (n + 1),
            (Equiv.Perm.decomposeFin.symm (q.succ, e)).SameCycle i j) ∧
            excedanceCount (n + 1)
              (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M then
            (1 : ℕ) else 0)) =
      (n + 1 - M) * (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) =>
          (∀ i j : Fin n, e.SameCycle i j) ∧ excedanceCount n e = M - 1)).card +
      M * (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) =>
          (∀ i j : Fin n, e.SameCycle i j) ∧ excedanceCount n e = M)).card := by
    have hcongr : ∀ q : Fin n, ∀ e : Equiv.Perm (Fin n),
        (if (∀ i j : Fin (n + 1),
          (Equiv.Perm.decomposeFin.symm (q.succ, e)).SameCycle i j) ∧
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M then
          (1 : ℕ) else 0) =
        (if (∀ i j : Fin n, e.SameCycle i j) ∧
          excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M then
          1 else 0) := by
      intro q e
      have hiff := circular_symm_succ n q e hn
      simp only [hiff]
    simp only [hcongr]
    have h := card_succ_fiber n
      (fun e : Equiv.Perm (Fin n) => ∀ i j : Fin n, e.SameCycle i j) M hM1 hMn
    beta_reduce at h
    have hb : (∑ q ∈ (Finset.univ : Finset (Fin n)),
          ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
            (if (∀ i j : Fin n, e.SameCycle i j) ∧
              excedanceCount (n + 1)
                (Equiv.Perm.decomposeFin.symm (q.succ, e)) = M then
              (1 : ℕ) else 0)) =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun qe : Fin n × Equiv.Perm (Fin n) =>
            (∀ i j : Fin n, qe.2.SameCycle i j) ∧
              excedanceCount (n + 1)
                (Equiv.Perm.decomposeFin.symm (qe.1.succ, qe.2)) = M)).card := by
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    rw [hb, h]
  rw [hzero, hsucc, zero_add]

private theorem circularEulerian_zero_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    circularEulerian n 0 = 0 := by
  rw [circularEulerian_eq_card n 0 (by omega)]
  have hempty : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (∀ i j : Fin n, σ.SameCycle i j) ∧ excedanceCount n σ = 0)) = ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    constructor
    · intro h
      obtain ⟨hcirc, hexc⟩ := h
      have hne : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
        intro h0
        have h01 := hcirc ⟨0, by omega⟩ ⟨1, by omega⟩
        have heq := h01.eq_of_left h0
        have hcon := congrArg Fin.val heq
        exact zero_ne_one hcon
      have hpos : (⟨0, by omega⟩ : Fin n) < σ ⟨0, by omega⟩ := by
        have hval : ((σ ⟨0, by omega⟩ : Fin n).val) ≠ 0 := by
          intro hz
          apply hne
          apply Fin.ext
          exact hz
        have hlt : (⟨0, by omega⟩ : Fin n).val < (σ ⟨0, by omega⟩).val := by
          have hz : (⟨0, by omega⟩ : Fin n).val = 0 := rfl
          omega
        exact hlt
      have hcard : 0 < excedanceCount n σ := by
        unfold excedanceCount
        apply Finset.card_pos.mpr
        exact ⟨⟨0, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
      omega
    · intro h
      exact False.elim h
  rw [hempty, Finset.card_empty]

private theorem perm_eq_one_of_le (n : ℕ) (σ : Equiv.Perm (Fin n))
    (hle : ∀ i, σ i ≤ i) : σ = 1 := by
  by_contra hne
  have hex : ∃ i, σ i < i := by
    by_contra hall
    push Not at hall
    have heq : σ = 1 := Equiv.ext fun i => le_antisymm (hle i) (hall i)
    exact hne heq
  obtain ⟨i₀, hi₀⟩ := hex
  have hne_s : (Finset.univ.filter (fun i : Fin n => σ i < i)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  set m : Fin n := (Finset.univ.filter (fun i : Fin n => σ i < i)).min' hne_s
  have hm_mem : m ∈ Finset.univ.filter (fun i : Fin n => σ i < i) :=
    Finset.min'_mem _ _
  have hm_lt : σ m < m := (Finset.mem_filter.mp hm_mem).2
  have hsm_le : σ (σ m) ≤ σ m := hle _
  by_cases hlt : σ (σ m) < σ m
  · have hmem2 : σ m ∈ Finset.univ.filter (fun i : Fin n => σ i < i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle2 : m ≤ σ m := Finset.min'_le _ _ hmem2
    exact absurd (lt_of_lt_of_le hm_lt hle2) (lt_irrefl _)
  · have heq : σ (σ m) = σ m := le_antisymm hsm_le (le_of_not_gt hlt)
    have heq2 : σ m = m := by
      have hcon := congrArg (⇑σ.symm) heq
      simp only [Equiv.symm_apply_apply] at hcon
      exact hcon
    rw [heq2] at hm_lt
    exact absurd hm_lt (lt_irrefl _)

private theorem rAssociated_zero_zero (n : ℕ) : rAssociatedStirlingEulerian 0 n 0 = 1 := by
  rw [rAssociated_zero_eq_card]
  have hset : Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => excedanceCount n σ = 0) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hexc
      have hle : ∀ i, σ i ≤ i := by
        intro i
        by_contra hcon
        push Not at hcon
        have hpos : 0 < excedanceCount n σ := by
          unfold excedanceCount
          apply Finset.card_pos.mpr
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩⟩
        omega
      exact perm_eq_one_of_le n σ hle
    · intro h1
      subst h1
      unfold excedanceCount
      simp
  rw [hset, Finset.card_singleton]

private theorem circularEulerian_top (n : ℕ) : circularEulerian (n + 1) (n + 1) = 0 := by
  rw [circularEulerian_eq_card (n + 1) (n + 1) (by omega)]
  have hempty : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
      (∀ i j : Fin (n + 1), σ.SameCycle i j) ∧ excedanceCount (n + 1) σ = n + 1)) = ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    constructor
    · intro h
      have hlt := excedanceCount_lt_of_pos (n + 1) σ (by omega)
      omega
    · intro h
      exact False.elim h
  rw [hempty, Finset.card_empty]

private theorem rAssociated_zero_top (n : ℕ) (hn : 0 < n) :
    rAssociatedStirlingEulerian 0 n n = 0 := by
  rw [rAssociated_zero_eq_card]
  have hempty : (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => excedanceCount n σ = n)) = ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    constructor
    · intro h
      have hlt := excedanceCount_lt_of_pos n σ hn
      omega
    · intro h
      exact False.elim h
  rw [hempty, Finset.card_empty]

private theorem circular_eq_rAssociated (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm1 : 1 ≤ m)
    (hmn : m ≤ n) :
    circularEulerian n m = rAssociatedStirlingEulerian 0 (n - 1) (m - 1) := by
  revert m
  induction n, hn using Nat.le_induction with
  | base =>
    intro m hm1 hmn
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl
    · have hC : circularEulerian 2 1 = 1 := by decide
      have hA : rAssociatedStirlingEulerian 0 1 0 = 1 := rAssociated_zero_zero 1
      change circularEulerian 2 1 = rAssociatedStirlingEulerian 0 1 0
      rw [hC, hA]
    · have hC : circularEulerian 2 2 = 0 := by decide
      have hA : rAssociatedStirlingEulerian 0 1 1 = 0 :=
        rAssociated_zero_top 1 (by omega)
      change circularEulerian 2 2 = rAssociatedStirlingEulerian 0 1 1
      rw [hC, hA]
  | succ n hn ih =>
    intro m hm1 hmn
    by_cases hm_eq : m = n + 1
    · subst hm_eq
      rw [circularEulerian_top, rAssociated_zero_top ((n + 1) - 1) (by omega)]
    · have hmn' : m ≤ n := by omega
      have hC := circularEulerian_succ n m (by omega) hm1 hmn'
      by_cases hm1' : m = 1
      · subst hm1'
        have r1 : (1 : ℕ) - 1 = 0 := by omega
        rw [hC, r1, circularEulerian_zero_of_two_le n hn]
        have ih1 := ih 1 (by omega) (by omega)
        rw [ih1, r1, rAssociated_zero_zero, rAssociated_zero_zero]
        simp
      · have hm2 : 2 ≤ m := by omega
        have hA := rAssociated_zero_succ (n - 1) (m - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hA
        have ih1 := ih (m - 1) (by omega) (by omega)
        have ih2 := ih m hm1 hmn'
        rw [Nat.add_sub_cancel, hC, hA, ih1, ih2]
        have e1 : n + 1 - m = n - (m - 1) := by omega
        have e2 : m - 1 + 1 = m := by omega
        rw [e1, e2]

private theorem poly_identity (n : ℕ) (hn : 2 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), (circularEulerian n m : ℤ[X]) * X ^ m) =
      X * ∑ m ∈ Finset.range n,
        (rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * X ^ m := by
  simp only [Finset.sum_range_succ']
  have hC0 : circularEulerian n 0 = 0 := circularEulerian_zero_of_two_le n hn
  rw [hC0]
  simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h1 : 1 ≤ k + 1 := by omega
  have h2 : k + 1 ≤ n := by
    have hkr := Finset.mem_range.mp hk
    omega
  have hpt := circular_eq_rAssociated n hn (k + 1) h1 h2
  rw [Nat.add_sub_cancel] at hpt
  rw [hpt, pow_succ']
  ring

/-- **Circular Eulerian numbers are shifted Eulerian numbers.** An excedance of a permutation
$\sigma$ of $n$ objects $1, \dots, n$ is an index $i$ with $\sigma(i) > i$. Let $C_{n,m}$ be the
number of circular permutations of $n$ objects (permutations with a single cycle through all
$n \ge 1$ points) with exactly $m$ excedances, and let $A_{n,m}$ be the number of permutations of
$n$ objects with exactly $m$ excedances (the $0$-associated Stirling Eulerian number, which
counts the permutations all of whose cycle lengths exceed $0$, that is, all permutations). Then
$C_{1,0} = 1$; for all $n \ge 2$ and $1 \le m \le n$ we have $C_{n,m} = A_{n-1,m-1}$; and for
every $n \ge 2$ the polynomial identity $C_n(x) = x\,A_{n-1}(x)$ holds in $\mathbb{Z}[x]$, where
$C_n(x) = \sum_{m=0}^{n} C_{n,m} x^m$ and $A_{n-1}(x) = \sum_{m=0}^{n-1} A_{n-1,m} x^m$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 5 (`jis-2025-25.5.7-thm-5`). -/
public theorem circularEulerian_eq_eulerian :
    circularEulerian 1 0 = 1 ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n →
      circularEulerian n m = rAssociatedStirlingEulerian 0 (n - 1) (m - 1)) ∧
    ∀ n : ℕ, 2 ≤ n →
      (∑ m ∈ Finset.range (n + 1), (circularEulerian n m : ℤ[X]) * X ^ m) =
        X * ∑ m ∈ Finset.range n,
          (rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * X ^ m := by
  refine ⟨?_, ?_, ?_⟩
  · exact circularEulerian_small.2.1
  · intro n m hn hm1 hmn
    exact circular_eq_rAssociated n hn m hm1 hmn
  · intro n hn
    exact poly_identity n hn

end MetaMathlibExt
