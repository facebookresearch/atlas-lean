/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recurrence for the $r$-associated Stirling Eulerian numbers

Classify the permutations of $\{0, \dots, n\}$ all of whose cycles are longer than $r$ by the
cycle through the largest point $n$. When that cycle has exactly $r + 1$ points, the count is
`card_rAssociated_lastCycle_card`. Otherwise removing $n$ from its cycle leaves a permutation
$\tau$ of $\{0, \dots, n - 1\}$ all of whose cycles are longer than $r$, and every such $\tau$
arises from inserting $n$ just before any of its points $k$. The predecessor of $k$ becomes an
excedance and $n$ is not one, so the excedance count is unchanged when that predecessor already was
an excedance ($m$ choices of $k$ when $\tau$ has $m$ excedances) and goes up by one otherwise
($n + 1 - m$ choices when $\tau$ has $m - 1$).

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling Eulerian
  Numbers and Their q-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7,
  Theorem 30 and its proof.
-/

namespace MetaMathlibExt

namespace rAssociatedStirlingEulerian_recurrence

open Equiv Equiv.Perm

-- Inserting the largest point `N` into a permutation of `{0, …, N - 1}`: with `some k`, just
-- before `k` in its cycle; with `none`, as a fixed point.
private noncomputable def insertLast (N : ℕ) : Option (Fin N) × Perm (Fin N) ≃ Perm (Fin (N + 1)) :=
  Equiv.Perm.decomposeOption.symm.trans (Equiv.permCongr finSuccEquivLast.symm)

private theorem insertLast_last {N : ℕ} (k : Fin N) (τ : Perm (Fin N)) :
    insertLast N (some k, τ) (Fin.last N) = Fin.castSucc k := by
  simp [insertLast, Equiv.permCongr_apply, Equiv.Perm.decomposeOption_symm_apply]

private theorem insertLast_castSucc {N : ℕ} (k : Fin N) (τ : Perm (Fin N)) (x : Fin N) :
    insertLast N (some k, τ) (Fin.castSucc x) =
      if τ x = k then Fin.last N else Fin.castSucc (τ x) := by
  simp only [insertLast, Equiv.trans_apply, Equiv.permCongr_apply,
    Equiv.Perm.decomposeOption_symm_apply, Equiv.symm_symm, Perm.mul_apply,
    finSuccEquivLast_castSucc, Equiv.optionCongr_apply, Option.map_some]
  by_cases h : τ x = k
  · subst h
    simp
  · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
    simp [h]

private theorem insertLast_none_last {N : ℕ} (τ : Perm (Fin N)) :
    insertLast N (none, τ) (Fin.last N) = Fin.last N := by
  simp [insertLast, Equiv.permCongr_apply, Equiv.Perm.decomposeOption_symm_apply]

-- Each step of `τ` is one or two steps of the inserted permutation.
private theorem sameCycle_insertLast_of {N : ℕ} (k : Fin N) (τ : Perm (Fin N)) {x y : Fin N}
    (h : τ.SameCycle x y) :
    (insertLast N (some k, τ)).SameCycle (Fin.castSucc x) (Fin.castSucc y) := by
  set σ := insertLast N (some k, τ)
  have step (z : Fin N) : σ.SameCycle (Fin.castSucc z) (Fin.castSucc (τ z)) := by
    by_cases hz : τ z = k
    · have h1 : σ (Fin.castSucc z) = Fin.last N := by simp [σ, insertLast_castSucc, hz]
      have h2 : σ (σ (Fin.castSucc z)) = Fin.castSucc (τ z) := by
        rw [h1, insertLast_last, hz]
      rw [← h2, sameCycle_apply_right, sameCycle_apply_right]
    · have h1 : σ (Fin.castSucc z) = Fin.castSucc (τ z) := by simp [σ, insertLast_castSucc, hz]
      rw [← h1, sameCycle_apply_right]
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (step _)

-- Collapsing the largest point onto `k` maps steps of the inserted permutation into cycles of `τ`.
private theorem sameCycle_of_insertLast {N : ℕ} (k : Fin N) (τ : Perm (Fin N))
    {a b : Fin (N + 1)} (h : (insertLast N (some k, τ)).SameCycle a b) :
    τ.SameCycle (Fin.lastCases k id a) (Fin.lastCases k id b) := by
  set σ := insertLast N (some k, τ)
  have step (c : Fin (N + 1)) : τ.SameCycle (Fin.lastCases k id c) (Fin.lastCases k id (σ c)) := by
    refine Fin.lastCases ?_ (fun z => ?_) c
    · simpa [σ, insertLast_last] using SameCycle.refl τ k
    · by_cases hz : τ z = k
      · simp only [σ, insertLast_castSucc, hz, ↓reduceIte, Fin.lastCases_last,
          Fin.lastCases_castSucc, id]
        rw [← hz, sameCycle_apply_right]
      · simp only [σ, insertLast_castSucc, hz, ↓reduceIte, Fin.lastCases_castSucc, id]
        rw [sameCycle_apply_right]
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (step _)

private theorem sameCycle_insertLast_iff {N : ℕ} (k : Fin N) (τ : Perm (Fin N)) (x y : Fin N) :
    (insertLast N (some k, τ)).SameCycle (Fin.castSucc x) (Fin.castSucc y) ↔ τ.SameCycle x y :=
  ⟨fun h => by simpa using sameCycle_of_insertLast k τ h, sameCycle_insertLast_of k τ⟩

private theorem sameCycle_insertLast_last_iff {N : ℕ} (k : Fin N) (τ : Perm (Fin N)) (y : Fin N) :
    (insertLast N (some k, τ)).SameCycle (Fin.last N) (Fin.castSucc y) ↔ τ.SameCycle k y := by
  refine ⟨fun h => by simpa using sameCycle_of_insertLast k τ h, fun h => ?_⟩
  have h1 : (insertLast N (some k, τ)).SameCycle (Fin.last N) (Fin.castSucc k) := by
    rw [← insertLast_last k τ, sameCycle_apply_right]
  exact h1.trans (sameCycle_insertLast_of k τ h)

-- The excedances: the predecessor of `k` becomes an excedance, the largest point is not one.
private theorem excedanceCount_insertLast {N : ℕ} (k : Fin N) (τ : Perm (Fin N)) :
    excedanceCount (N + 1) (insertLast N (some k, τ)) + (if τ.symm k < k then 1 else 0) =
      excedanceCount N τ + 1 := by
  rw [excedanceCount_eq_sum, excedanceCount_eq_sum, Fin.sum_univ_castSucc]
  have hlast : ¬ Fin.last N < insertLast N (some k, τ) (Fin.last N) := by
    rw [insertLast_last]
    exact not_lt.mpr (Fin.le_last _)
  simp only [hlast, ↓reduceIte, add_zero]
  set i₀ := τ.symm k
  have hi₀ : τ i₀ = k := τ.apply_symm_apply k
  have hcs (x : Fin N) : (if Fin.castSucc x < insertLast N (some k, τ) (Fin.castSucc x)
      then 1 else 0) = if τ x = k then 1 else (if x < τ x then 1 else 0) := by
    rw [insertLast_castSucc]
    by_cases hx : τ x = k
    · simp [hx, Fin.castSucc_lt_last]
    · simp [hx, Fin.castSucc_lt_castSucc_iff]
  simp only [hcs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ (fun x => if x < τ x then 1 else 0) (Finset.mem_univ i₀)]
  rw [Finset.sum_congr rfl (g := fun x => if x < τ x then 1 else 0) fun x hx => by
    simp only [show ¬ τ x = k from fun h => (Finset.mem_erase.mp hx).1
      (τ.injective (h.trans hi₀.symm)), ↓reduceIte]]
  simp only [hi₀, ↓reduceIte]
  omega

private theorem card_orbit_insertLast_last {N : ℕ} (k : Fin N) (τ : Perm (Fin N)) :
    (Finset.univ.filter fun b => (insertLast N (some k, τ)).SameCycle (Fin.last N) b).card =
      (Finset.univ.filter fun y => τ.SameCycle k y).card + 1 := by
  have h : (Finset.univ.filter fun b => (insertLast N (some k, τ)).SameCycle (Fin.last N) b) =
      insert (Fin.last N) ((Finset.univ.filter fun y => τ.SameCycle k y).map Fin.castSuccEmb) := by
    ext b
    induction b using Fin.lastCases with
    | last => simpa using SameCycle.refl (insertLast N (some k, τ)) (Fin.last N)
    | cast y => simp [sameCycle_insertLast_last_iff, Fin.castSucc_ne_last]
  rw [h, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]

-- Removing the largest point from a cycle of length at least `r + 2` keeps all cycles longer
-- than `r`, and conversely.
private theorem associated_insertLast_iff {r N : ℕ} (k : Fin N) (τ : Perm (Fin N)) :
    (IsRAssociatedCyclePerm r (N + 1) (insertLast N (some k, τ)) ∧
      (Finset.univ.filter fun b =>
        (insertLast N (some k, τ)).SameCycle (Fin.last N) b).card ≠ r + 1) ↔
      IsRAssociatedCyclePerm r N τ := by
  simp only [isRAssociatedCyclePerm_iff_card_sameCycle]
  rw [card_orbit_insertLast_last]
  constructor
  · rintro ⟨h, hne⟩ x
    have hl := h (Fin.last N)
    rw [card_orbit_insertLast_last] at hl
    by_cases hx : τ.SameCycle x k
    · have he : (Finset.univ.filter fun y => τ.SameCycle x y) =
          Finset.univ.filter fun y => τ.SameCycle k y := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hx.symm.trans h, fun h => hx.trans h⟩
      rw [he]
      omega
    · have hsub : (Finset.univ.filter fun b =>
          (insertLast N (some k, τ)).SameCycle (Fin.castSucc x) b) ⊆
            (Finset.univ.filter fun y => τ.SameCycle x y).map Fin.castSuccEmb := by
        intro b hb
        rw [Finset.mem_filter] at hb
        induction b using Fin.lastCases with
        | last => exact absurd (by simpa using sameCycle_of_insertLast k τ hb.2) hx
        | cast y => simpa [sameCycle_insertLast_iff] using hb.2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_map] at h1
      have h2 := h (Fin.castSucc x)
      omega
  · intro h
    refine ⟨fun b => ?_, by have := h k; omega⟩
    induction b using Fin.lastCases with
    | last => rw [card_orbit_insertLast_last]; have := h k; omega
    | cast x =>
      have hsub : (Finset.univ.filter fun y => τ.SameCycle x y).map Fin.castSuccEmb ⊆
          Finset.univ.filter fun b =>
            (insertLast N (some k, τ)).SameCycle (Fin.castSucc x) b := by
        intro b hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact sameCycle_insertLast_of k τ hy
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_map] at h1
      have h2 := h x
      omega

-- For a fixed `τ`, the insertion points giving `m` excedances: the `m` excedance targets when `τ`
-- has `m` excedances, the other `N - (m - 1)` points when it has `m - 1`.
private theorem card_insertion_points {N : ℕ} (m : ℕ) (τ : Perm (Fin N)) :
    (Finset.univ.filter fun k : Fin N =>
        excedanceCount (N + 1) (insertLast N (some k, τ)) = m).card =
      (if excedanceCount N τ = m then m else 0) +
        (if excedanceCount N τ + 1 = m then N - excedanceCount N τ else 0) := by
  have hpre : (Finset.univ.filter fun k : Fin N => τ.symm k < k).card = excedanceCount N τ := by
    have h : (Finset.univ.filter fun k : Fin N => τ.symm k < k) =
        (Finset.univ.filter fun i : Fin N => i < τ i).map τ.toEmbedding := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro h
        exact ⟨τ.symm k, by simpa using h, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        simpa using hi
    rw [h, Finset.card_map, excedanceCount]
  have hnot : (Finset.univ.filter fun k : Fin N => ¬ τ.symm k < k).card =
      N - excedanceCount N τ := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Fin N => τ.symm k < k)
    rw [Finset.card_univ, Fintype.card_fin, hpre] at h
    omega
  have hexc (k : Fin N) := excedanceCount_insertLast k τ
  by_cases h1 : excedanceCount N τ = m
  · have h : (Finset.univ.filter fun k : Fin N =>
        excedanceCount (N + 1) (insertLast N (some k, τ)) = m) =
          Finset.univ.filter fun k => τ.symm k < k := by
      refine Finset.filter_congr fun k _ => ?_
      have := hexc k
      by_cases hk : τ.symm k < k <;> simp only [hk, ↓reduceIte, iff_true, iff_false] at this ⊢ <;>
        omega
    rw [h, hpre]
    split_ifs <;> omega
  · by_cases h2 : excedanceCount N τ + 1 = m
    · have h : (Finset.univ.filter fun k : Fin N =>
          excedanceCount (N + 1) (insertLast N (some k, τ)) = m) =
            Finset.univ.filter fun k => ¬ τ.symm k < k := by
        refine Finset.filter_congr fun k _ => ?_
        have := hexc k
        by_cases hk : τ.symm k < k <;>
          simp only [hk, ↓reduceIte, iff_true, iff_false, not_true_eq_false, not_false_eq_true]
            at this ⊢ <;> omega
      rw [h, hnot]
      split_ifs
      omega
    · have h : (Finset.univ.filter fun k : Fin N =>
          excedanceCount (N + 1) (insertLast N (some k, τ)) = m) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun k _ => ?_
        have := hexc k
        split_ifs at this <;> omega
      rw [h, Finset.card_empty]
      split_ifs
      omega

-- Summing over `τ`, the insertions with `m` excedances.
private theorem card_insert_case (r N m : ℕ) :
    ((Finset.univ : Finset (Fin N × Perm (Fin N))).filter fun p =>
        IsRAssociatedCyclePerm r N p.2 ∧
          excedanceCount (N + 1) (insertLast N (some p.1, p.2)) = m).card =
      m * rAssociatedStirlingEulerian r N m +
        (if m = 0 then 0 else (N + 1 - m) * rAssociatedStirlingEulerian r N (m - 1)) := by
  have hA (j : ℕ) : rAssociatedStirlingEulerian r N j = ∑ τ : Perm (Fin N),
      if IsRAssociatedCyclePerm r N τ ∧ excedanceCount N τ = j then 1 else 0 := by
    rw [rAssociatedStirlingEulerian, Finset.filter_filter, Finset.card_filter]
  have hinner (τ : Perm (Fin N)) :
      (∑ k : Fin N, if IsRAssociatedCyclePerm r N τ ∧
          excedanceCount (N + 1) (insertLast N (some k, τ)) = m then 1 else 0) =
        (if IsRAssociatedCyclePerm r N τ ∧ excedanceCount N τ = m then m else 0) +
          (if m = 0 then 0 else
            if IsRAssociatedCyclePerm r N τ ∧ excedanceCount N τ = m - 1 then N + 1 - m
            else 0) := by
    by_cases hτ : IsRAssociatedCyclePerm r N τ
    · simp only [hτ, true_and]
      rw [← Finset.card_filter, card_insertion_points]
      split_ifs <;> omega
    · simp [hτ]
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hinner]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp
  · split_ifs with hm0
    · simp
    · rw [hA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> simp

-- The permutations whose largest point lies in a cycle of length other than `r + 1` are the
-- insertions into `r`-associated permutations of the other points.
private theorem card_long_case (r N m : ℕ) :
    ((Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter (fun σ =>
        excedanceCount (N + 1) σ = m ∧
          ¬ (Finset.univ.filter fun x => σ.SameCycle (Fin.last N) x).card = r + 1)).card =
      ((Finset.univ : Finset (Fin N × Perm (Fin N))).filter fun p =>
        IsRAssociatedCyclePerm r N p.2 ∧
          excedanceCount (N + 1) (insertLast N (some p.1, p.2)) = m).card := by
  symm
  refine Finset.card_bij (fun p _ => insertLast N (some p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨k, τ⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have h := (associated_insertLast_iff (r := r) k τ).mpr hp.1
    exact ⟨h.1, hp.2, h.2⟩
  · rintro ⟨k, τ⟩ _ ⟨k', τ'⟩ _ h
    have h' := (insertLast N).injective h
    simp only [Prod.mk.injEq, Option.some.injEq] at h'
    exact Prod.ext h'.1 h'.2
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨⟨a, τ⟩, hp⟩ : ∃ p, insertLast N p = σ := ⟨_, (insertLast N).apply_symm_apply σ⟩
    subst hp
    cases a with
    | none =>
      exfalso
      have hfix := insertLast_none_last τ
      have hone : (Finset.univ.filter fun x =>
          (insertLast N (none, τ)).SameCycle (Fin.last N) x) = {Fin.last N} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => (h.eq_of_left hfix).symm, fun h => h ▸ SameCycle.refl _ _⟩
      have hr := (isRAssociatedCyclePerm_iff_card_sameCycle r (N + 1) _).mp hσ.1 (Fin.last N)
      rw [hone, Finset.card_singleton] at hr
      apply hσ.2.2
      rw [hone, Finset.card_singleton]
      omega
    | some k =>
      refine ⟨(k, τ), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(associated_insertLast_iff k τ).mp ⟨hσ.1, hσ.2.2⟩, hσ.2.1⟩

end rAssociatedStirlingEulerian_recurrence

open rAssociatedStirlingEulerian_recurrence

/-- **Recurrence for the $r$-associated Stirling Eulerian numbers.** For natural numbers $r$, $n$,
$m$ let $A^r_{n,m}$ be the number of permutations $\sigma$ of $\{0, \dots, n-1\}$ with exactly
$m$ excedances (points $i$ with $\sigma(i) > i$) all of whose cycles (fixed points counted as
cycles of length one) have length greater than $r$, and for natural numbers $a$, $b$ let
$C_{a,b}$ be the circular Eulerian number, the number of permutations of $\{0, \dots, a-1\}$,
$a \ge 1$, that consist of a single cycle through all points and have exactly $b$ excedances
($C_{0,b} = 0$). If $m \le n$ and $n \ge r + 1$, then
$$A^r_{n,m} = m A^r_{n-1,m} + (n-m) A^r_{n-1,m-1} +
\binom{n-1}{r} \sum_{s=0}^{m} C_{r+1,s} A^r_{n-r-1,m-s},$$
where the term $(n-m) A^r_{n-1,m-1}$ is read as $0$ when $m = 0$.

The proof does not use the source's hypothesis $m \le n$, which is kept as `_hm`.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 30 (`jis-2025-25.5.7-thm-30`). -/
public theorem rAssociatedStirlingEulerian_recurrence (r n m : ℕ)
    (_hm : m ≤ n) (hn : r + 1 ≤ n) :
    rAssociatedStirlingEulerian r n m =
      m * rAssociatedStirlingEulerian r (n - 1) m +
        (if m = 0 then 0 else (n - m) * rAssociatedStirlingEulerian r (n - 1) (m - 1)) +
        (n - 1).choose r *
          ∑ s ∈ Finset.range (m + 1),
            circularEulerian (r + 1) s * rAssociatedStirlingEulerian r (n - r - 1) (m - s) := by
  -- The argument needs only `n ≥ 1`.
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h1 : N + 1 - r - 1 = N - r := by omega
  rw [Nat.add_sub_cancel, h1]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter
      (fun σ => excedanceCount (N + 1) σ = m))
    (fun σ => (Finset.univ.filter fun x => σ.SameCycle (Fin.last N) x).card = r + 1)
  have e1 : (((Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter
      (fun σ => excedanceCount (N + 1) σ = m)).filter
        fun σ => (Finset.univ.filter fun x => σ.SameCycle (Fin.last N) x).card = r + 1) =
      (Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter (fun σ =>
        excedanceCount (N + 1) σ = m ∧
          (Finset.univ.filter fun x => σ.SameCycle (Fin.last N) x).card = r + 1) := by
    rw [Finset.filter_filter]
  have e2 : (((Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter
      (fun σ => excedanceCount (N + 1) σ = m)).filter
        fun σ => ¬ (Finset.univ.filter fun x => σ.SameCycle (Fin.last N) x).card = r + 1) =
      (Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter (fun σ =>
        excedanceCount (N + 1) σ = m ∧
          ¬ (Finset.univ.filter fun x => σ.SameCycle (Fin.last N) x).card = r + 1) := by
    rw [Finset.filter_filter]
  rw [e1, e2, card_rAssociated_lastCycle_card r N r m le_rfl, card_long_case,
    card_insert_case] at hsplit
  rw [show rAssociatedStirlingEulerian r (N + 1) m =
    ((Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter
      (fun σ => excedanceCount (N + 1) σ = m)).card from rfl, ← hsplit]
  ring

end MetaMathlibExt
