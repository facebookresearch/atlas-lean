/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceShift

/-!
# Coprime pairs and rainbow power differences

The rainbow existence criterion assumes simultaneous unbounded count excess, a dominant
color, and positive coprime pairs in both other colors. Under rainbow-freeness, the density
assumption bounds non-dominant runs. Coprimality rules out two infinite progressions of the
opposite color. A generator without such a progression turns shifted maximal runs into
runs of its own color; a least-gap argument and the other coprime pair then force adjacent
maximal runs, contradicting their maximality. The argument never uses $k \ge 2$, so
`exists_rainbow_powDiff_of_coprime_pairs'` states the criterion for every exponent $k$; the
documented `exists_rainbow_powDiff_of_coprime_pairs` keeps the source's $k \ge 2$.
Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 1.
-/

namespace MetaMathlibExt

private theorem tail_of_coprime_shifts (P : ℕ → Prop) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hP : ∃ i : ℕ, 0 < i ∧ P i)
    (hshiftA : ∀ i : ℕ, 0 < i → P i → P (i + a))
    (hshiftB : ∀ i : ℕ, 0 < i → P i → P (i + b)) :
    ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, P (i + t) := by
  obtain ⟨i, hi, hPi⟩ := hP
  have hwalk (u v : ℕ) : P (i + u * a + v * b) := by
    induction v with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      induction u with
      | zero => simpa using hPi
      | succ u ih =>
        simpa only [Nat.succ_mul, Nat.add_assoc] using hshiftA (i + u * a) (by omega) ih
    | succ v ih =>
      simpa only [Nat.succ_mul, Nat.add_assoc] using
        hshiftB (i + u * a + v * b) (by omega) ih
  obtain ⟨m, hm⟩ := exists_forall_gcd_dvd_eq_add_mul a b ha hb
  refine ⟨i + (m + 1), by omega, fun t => ?_⟩
  obtain ⟨u, v, huv⟩ := hm (m + 1 + t) (by omega) (by simp [hcop.gcd_eq_one])
  have h := hwalk u v
  rw [Nat.add_assoc, ← huv] at h
  simpa only [Nat.add_assoc] using h

private theorem exists_max_length (Q : ℕ → Prop) (hQ : Q 1) (L : ℕ)
    (hbound : ∀ ℓ : ℕ, Q ℓ → ℓ ≤ L) :
    ∃ m : ℕ, 0 < m ∧ Q m ∧ ∀ ℓ : ℕ, Q ℓ → ℓ ≤ m := by
  classical
  let m := Nat.findGreatest Q L
  have hm : 1 ≤ m := Nat.le_findGreatest (hbound 1 hQ) hQ
  exact ⟨m, by omega, Nat.findGreatest_spec (hbound 1 hQ) hQ,
    fun ℓ hℓ => Nat.le_findGreatest (hbound ℓ hℓ) hℓ⟩

private theorem align_coprime_progressions (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (s t : ℕ) :
    ∃ u v : ℕ, s + u * a = t + v * b := by
  obtain ⟨r, hrA, hrB⟩ := Nat.chineseRemainder hcop s t
  let q := r + (s + t) * (a * b)
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hbig : s + t ≤ (s + t) * (a * b) := by
    simpa using Nat.mul_le_mul_left (s + t) hab
  have hs : s ≤ q := by dsimp [q]; omega
  have ht : t ≤ q := by dsimp [q]; omega
  have hqA : q ≡ s [MOD a] := by
    simpa [q, Nat.ModEq, Nat.add_mod, Nat.mul_mod] using hrA
  have hqB : q ≡ t [MOD b] := by
    simpa [q, Nat.ModEq, Nat.add_mod, Nat.mul_mod] using hrB
  obtain ⟨u, hu⟩ := hqA.symm.dvd'
  obtain ⟨v, hv⟩ := hqB.symm.dvd'
  refine ⟨u, v, ?_⟩
  rw [Nat.mul_comm a u] at hu
  rw [Nat.mul_comm b v] at hv
  omega

private theorem not_both_progressions (k : ℕ) (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (L : ℕ) (hbound : ∀ i ℓ : ℕ, 0 < i → c i ≠ R →
      (∀ t < ℓ, c (i + t) = c i) → ℓ ≤ L)
    (j₁ j₂ : ℕ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hcop : Nat.Coprime j₁ j₂)
    (hc₁ : c j₁ = G) :
    ¬ ((∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₁ ^ k) = B) ∧
      ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₂ ^ k) = B) := by
  classical
  rintro ⟨⟨i₁, hi₁, h₁⟩, ⟨i₂, hi₂, h₂⟩⟩
  let a := j₁ ^ k
  let b := j₂ ^ k
  let Q (ℓ : ℕ) := ∃ s u t : ℕ, 0 < s ∧ t < ℓ ∧ s + t = i₁ + u * a ∧
    ∀ r < ℓ, c (s + r) = B
  have hQ : Q 1 := by
    refine ⟨i₁, 0, 0, hi₁, by omega, by simp, fun r hr => ?_⟩
    have hr0 : r = 0 := by omega
    simpa only [hr0, Nat.add_zero, Nat.zero_mul] using h₁ 0
  have hQbound (ℓ : ℕ) (hℓ : Q ℓ) : ℓ ≤ L := by
    obtain ⟨s, u, t, hs, ht, hst, hrun⟩ := hℓ
    have hsB : c s = B := by simpa using hrun 0 (by omega)
    exact hbound s ℓ hs (hsB ▸ hRB.symm) (fun r hr => (hrun r hr).trans hsB.symm)
  obtain ⟨m, hm, ⟨s, u, t, hs, ht, hst, hrun⟩, hmax⟩ := exists_max_length Q hQ L hQbound
  have hshift (v : ℕ) : ∀ r < m, c (s + v * a + r) = B := by
    induction v with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using hrun
    | succ v ih =>
      obtain ⟨e, he, hnew⟩ :=
        (monochromatic_shift_of_rainbowFree_powDiff k c hrf R G B hRG hRB hBG.symm
          hdom j₁ hj₁ hc₁ (s + v * a) m (by omega) ih).1
      have hpoint : c (s + v * a + a + t) = B := by
        have heq : s + v * a + a + t = i₁ + (u + v + 1) * a := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega
        rw [heq]
        exact h₁ _
      have heB : e = B := (hnew t ht).symm.trans hpoint
      simpa only [Nat.succ_mul, Nat.add_assoc, heB] using hnew
  obtain ⟨v, w, hvw⟩ := align_coprime_progressions a b
    (Nat.pow_pos hj₁) (Nat.pow_pos hj₂) (hcop.pow k k) (s + m) i₂
  have hend : c (s + v * a + m) = B := by
    have heq : s + v * a + m = i₂ + w * b := by omega
    rw [heq]
    exact h₂ w
  have hlong : Q (m + 1) := by
    refine ⟨s + v * a, u + v, t, by omega, by omega, ?_, fun r hr => ?_⟩
    · simp only [Nat.add_mul]
      omega
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · exact hshift v r hlt
      · exact hend
  have h := hmax (m + 1) hlong
  omega


private theorem false_of_no_progression (k : ℕ) (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (L : ℕ) (hbound : ∀ i ℓ : ℕ, 0 < i → c i ≠ R →
      (∀ t < ℓ, c (i + t) = c i) → ℓ ≤ L)
    (i₁ i₂ : ℕ) (hi₁ : 0 < i₁) (hi₂ : 0 < i₂) (hcop : Nat.Coprime i₁ i₂)
    (hc₁ : c i₁ = B) (hc₂ : c i₂ = B)
    (j : ℕ) (hj : 0 < j) (hcj : c j = G)
    (hnoA : ¬ ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j ^ k) = B) : False := by
  classical
  let Q (ℓ : ℕ) := ∃ i : ℕ, 0 < i ∧
    ((∀ t < ℓ, c (i + t) = B) ∨ ∀ t < ℓ, c (i + t) = G)
  have hQ : Q 1 := by
    refine ⟨i₁, hi₁, Or.inl (fun t ht => ?_)⟩
    have ht0 : t = 0 := by omega
    simpa only [ht0, Nat.add_zero] using hc₁
  have hQbound (ℓ : ℕ) (hℓ : Q ℓ) : ℓ ≤ L := by
    by_cases hzero : ℓ = 0
    · omega
    obtain ⟨i, hi, hB | hG⟩ := hℓ
    · have hiB : c i = B := by simpa using hB 0 (by omega)
      exact hbound i ℓ hi (hiB ▸ hRB.symm) (fun t ht => (hB t ht).trans hiB.symm)
    · have hiG : c i = G := by simpa using hG 0 (by omega)
      exact hbound i ℓ hi (hiG ▸ hRG.symm) (fun t ht => (hG t ht).trans hiG.symm)
  obtain ⟨m, hm, ⟨x₀, hx₀, hblock₀⟩, hmax⟩ := exists_max_length Q hQ L hQbound
  let RunB (i : ℕ) := ∀ t < m, c (i + t) = B
  let RunG (i : ℕ) := ∀ t < m, c (i + t) = G
  let Block (i : ℕ) := RunB i ∨ RunG i
  let a := j ^ k
  have ha : 0 < a := Nat.pow_pos hj
  have hcolors (i : ℕ) (hblock : Block i) : c i = B ∨ c i = G := by
    rcases hblock with hB | hG
    · exact Or.inl (by simpa using hB 0 hm)
    · exact Or.inr (by simpa using hG 0 hm)
  have hmono (i : ℕ) (hblock : Block i) : ∀ t < m, c (i + t) = c i := by
    rcases hblock with hB | hG
    · have hiB : c i = B := by simpa using hB 0 hm
      exact fun t ht => (hB t ht).trans hiB.symm
    · have hiG : c i = G := by simpa using hG 0 hm
      exact fun t ht => (hG t ht).trans hiG.symm
  have hneighbor (i : ℕ) (hi : 0 < i) (hiColors : c i = B ∨ c i = G)
      (hiNext : c (i + 1) = B ∨ c (i + 1) = G) : c (i + 1) = c i := by
    by_contra hne
    have hI : Finset.Ico i (i + 2) = {i, i + 1} := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hpair : (Finset.Ico i (i + 2)).image c = {c i, c (i + 1)} := by simp [hI]
    have hR := hdom i 2 hi (hpair ▸ Finset.card_pair (fun h => hne h.symm))
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with hR | hR
    · rcases hiColors with hB | hG
      · exact hRB (hR.trans hB)
      · exact hRG (hR.trans hG)
    · rcases hiNext with hB | hG
      · exact hRB (hR.trans hB)
      · exact hRG (hR.trans hG)
  have hnoadj (i : ℕ) (hi : 0 < i) (hblock : Block i) (hnext : Block (i + 1)) : False := by
    have hsame := hneighbor i hi (hcolors i hblock) (hcolors (i + 1) hnext)
    have hrun : ∀ t < m + 1, c (i + t) = c i := by
      intro t ht
      cases t with
      | zero => simp
      | succ t =>
        have heq : i + (t + 1) = i + 1 + t := by omega
        rw [heq]
        exact (hmono (i + 1) hnext t (by omega)).trans hsame
    have hlong : Q (m + 1) := by
      refine ⟨i, hi, ?_⟩
      rcases hcolors i hblock with hB | hG
      · exact Or.inl (fun t ht => (hrun t ht).trans hB)
      · exact Or.inr (fun t ht => (hrun t ht).trans hG)
    have h := hmax (m + 1) hlong
    omega
  have hconvert (i : ℕ) (h : ∃ e : Fin 3, (e = B ∨ e = G) ∧
      ∀ t < m, c (i + t) = e) : Block i := by
    obtain ⟨e, he, hrun⟩ := h
    rcases he with rfl | rfl
    · exact Or.inl hrun
    · exact Or.inr hrun
  have hshiftG (i : ℕ) (hi : 0 < i) (hG : RunG i)
      (z : ℕ) (hz : 0 < z) (hcz : c z = B) : Block (i + z ^ k) :=
    hconvert _ (monochromatic_shift_of_rainbowFree_powDiff k c hrf R B G hRB hRG hBG
      hdom z hz hcz i m hi hG).1
  have hshiftB (i : ℕ) (hi : 0 < i) (hB : RunB i) :
      Block (i + a) ∧ (a < i → Block (i - a)) := by
    have h := monochromatic_shift_of_rainbowFree_powDiff k c hrf R G B hRG hRB hBG.symm
      hdom j hj hcj i m hi hB
    constructor
    · obtain ⟨e, he, hrun⟩ := h.1
      rcases he with rfl | rfl
      · exact Or.inr hrun
      · exact Or.inl hrun
    · intro hleft
      obtain ⟨e, he, hrun⟩ := h.2 hleft
      rcases he with rfl | rfl
      · exact Or.inr hrun
      · exact Or.inl hrun
  have hrestore (i : ℕ) (hi : 0 < i) (hblock : Block i) :
      ∃ q : ℕ, RunG (i + q * a) := by
    rcases hblock with hB | hG
    · by_contra! hnone
      have hwalk (t : ℕ) : RunB (i + t * a) := by
        induction t with
        | zero => simpa only [Nat.zero_mul, Nat.add_zero] using hB
        | succ t ih =>
          have h := (hshiftB (i + t * a) (by omega) ih).1
          have heq : i + t * a + a = i + (t + 1) * a := by
            simp only [Nat.succ_mul, Nat.add_assoc]
          rw [heq] at h
          exact h.resolve_right (hnone (t + 1))
      apply hnoA
      refine ⟨i, hi, fun t => ?_⟩
      simpa only [Nat.add_zero] using hwalk t 0 hm
    · exact ⟨0, by simpa only [Nat.zero_mul, Nat.add_zero] using hG⟩
  have hmove (i : ℕ) (hi : 0 < i) (hG : RunG i)
      (z : ℕ) (hz : 0 < z) (hcz : c z = B) :
      ∃ q : ℕ, RunG (i + z ^ k + q * a) :=
    hrestore (i + z ^ k) (by omega) (hshiftG i hi hG z hz hcz)
  obtain ⟨q₀, hq₀⟩ := hrestore x₀ hx₀ hblock₀
  let x := x₀ + q₀ * a
  have hx : 0 < x := by dsimp [x]; omega
  have hxG : RunG x := hq₀
  have hwalk (u v : ℕ) : ∃ q : ℕ, RunG (x + u * i₁ ^ k + v * i₂ ^ k + q * a) := by
    induction v with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      induction u with
      | zero => exact ⟨0, by simpa only [Nat.zero_mul, Nat.add_zero] using hxG⟩
      | succ u ih =>
        obtain ⟨q, hq⟩ := ih
        obtain ⟨r, hr⟩ := hmove (x + u * i₁ ^ k + q * a) (by omega) hq i₁ hi₁ hc₁
        exact ⟨q + r, by simpa only [Nat.succ_mul, Nat.add_mul, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using hr⟩
    | succ v ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨r, hr⟩ := hmove (x + u * i₁ ^ k + v * i₂ ^ k + q * a)
        (by omega) hq i₂ hi₂ hc₂
      exact ⟨q + r, by simpa only [Nat.succ_mul, Nat.add_mul, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hr⟩
  obtain ⟨N, hN⟩ := exists_forall_gcd_dvd_eq_add_mul (i₁ ^ k) (i₂ ^ k)
    (Nat.pow_pos hi₁) (Nat.pow_pos hi₂)
  have hNa : N + 1 ≤ (N + 1) * a := by
    simpa using Nat.mul_le_mul_left (N + 1) (show 1 ≤ a by omega)
  obtain ⟨u, v, huv⟩ := hN (1 + (N + 1) * a) (by omega)
    (by simp [(hcop.pow k k).gcd_eq_one])
  obtain ⟨q, hq⟩ := hwalk u v
  have heq : x + u * i₁ ^ k + v * i₂ ^ k + q * a = x + (N + 1 + q) * a + 1 := by
    rw [Nat.add_assoc x (u * i₁ ^ k) (v * i₂ ^ k), ← huv]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hgap : ∃ n i : ℕ, 0 < i ∧ Block i ∧ Block (i + n * a + 1) :=
    ⟨N + 1 + q, x, hx, Or.inr hxG, Or.inr (heq ▸ hq)⟩
  generalize hn : Nat.find hgap = n at *
  have hpair := Nat.find_spec hgap
  rw [hn] at hpair
  cases n with
  | zero =>
    obtain ⟨i, hi, hblock, hnext⟩ := hpair
    exact hnoadj i hi hblock (by simpa only [Nat.zero_mul, Nat.add_zero] using hnext)
  | succ n =>
    have hsmall : ¬ ∃ i : ℕ, 0 < i ∧ Block i ∧ Block (i + n * a + 1) := by
      intro h
      have hle := Nat.find_min' hgap h
      omega
    let gap := (n + 1) * a + 1
    have hboth (i : ℕ) (hi : 0 < i) (hblock : Block i) (hnext : Block (i + gap)) :
        RunG i ∧ RunG (i + gap) := by
      constructor
      · rcases hblock with hB | hG
        · apply False.elim
          apply hsmall
          refine ⟨i + a, by omega, (hshiftB i hi hB).1, ?_⟩
          simpa only [gap, Nat.succ_mul, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hnext
        · exact hG
      · rcases hnext with hB | hG
        · apply False.elim
          apply hsmall
          have hleft : a < i + gap := by dsimp [gap]; rw [Nat.succ_mul]; omega
          have hshift := (hshiftB (i + gap) (by omega) hB).2 hleft
          have hsub : i + gap - a = i + n * a + 1 := by
            dsimp [gap]
            rw [Nat.succ_mul]
            omega
          exact ⟨i, hi, hblock, hsub ▸ hshift⟩
        · exact hG
    have hstep (i : ℕ) (hi : 0 < i) (hGi : RunG i) (hGnext : RunG (i + gap))
        (z : ℕ) (hz : 0 < z) (hcz : c z = B) :
        RunG (i + z ^ k) ∧ RunG (i + z ^ k + gap) := by
      apply hboth (i + z ^ k) (by omega) (hshiftG i hi hGi z hz hcz)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hshiftG (i + gap) (by omega) hGnext z hz hcz
    obtain ⟨i, hi, hblock, hnext⟩ := hpair
    have hGi := hboth i hi hblock (by simpa only [gap, Nat.add_assoc] using hnext)
    obtain ⟨s, hs, htail⟩ := tail_of_coprime_shifts
      (fun i => RunG i ∧ RunG (i + gap)) (i₁ ^ k) (i₂ ^ k)
      (Nat.pow_pos hi₁) (Nat.pow_pos hi₂) (hcop.pow k k) ⟨i, hi, hGi⟩
      (fun i hi h => hstep i hi h.1 h.2 i₁ hi₁ hc₁)
      (fun i hi h => hstep i hi h.1 h.2 i₂ hi₂ hc₂)
    exact hnoadj s hs (Or.inr (by simpa only [Nat.add_zero] using (htail 0).1))
      (Or.inr (htail 1).1)


@[expose] public section

-- The criterion for every exponent `k`: the argument of Theorem 1 of Ansaldi, Cowley, Green,
-- Kim and Rapp (INTEGERS 24 (2024), A105) never uses `2 ≤ k`.
public theorem exists_rainbow_powDiff_of_coprime_pairs' (k : ℕ)
    (c : ℕ → Fin 3) (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
    (hdens : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Finset.Icc 1 n).filter fun x => c x = e).card : ℝ) - n / n₀)
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (hB : ∃ i₁ i₂ : ℕ, 0 < i₁ ∧ 0 < i₂ ∧ Nat.Coprime i₁ i₂ ∧ c i₁ = B ∧ c i₂ = B)
    (hG : ∃ j₁ j₂ : ℕ, 0 < j₁ ∧ 0 < j₂ ∧ Nat.Coprime j₁ j₂ ∧ c j₁ = G ∧ c j₂ = G) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ k ∧
      c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z := by
  classical
  by_contra h
  have hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) := by
    intro x y z hx hy hz hxyz hcolors
    exact h ⟨x, y, z, hx, hy, hz, hxyz, hcolors⟩
  obtain ⟨L, hbound⟩ := nondominant_string_length_bounded k c hrf n₀ hn₀ hdens R hdom
  obtain ⟨i₁, i₂, hi₁, hi₂, hiCop, hci₁, hci₂⟩ := hB
  obtain ⟨j₁, j₂, hj₁, hj₂, hjCop, hcj₁, hcj₂⟩ := hG
  have hnotboth := not_both_progressions k c hrf R B G hRB hRG hBG hdom L hbound
    j₁ j₂ hj₁ hj₂ hjCop hcj₁
  by_cases hA₁ : ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₁ ^ k) = B
  · exact false_of_no_progression k c hrf R B G hRB hRG hBG hdom L hbound
      i₁ i₂ hi₁ hi₂ hiCop hci₁ hci₂ j₂ hj₂ hcj₂ (fun hA₂ => hnotboth ⟨hA₁, hA₂⟩)
  · exact false_of_no_progression k c hrf R B G hRB hRG hBG hdom L hbound
      i₁ i₂ hi₁ hi₂ hiCop hci₁ hci₂ j₁ hj₁ hcj₁ hA₁

/-- **Coprime pairs in both non-dominant colors force a rainbow solution of $x - y = z^k$.**
Let $k \ge 2$ and $n_0 \ge 2$ be integers, and let $c$ be a coloring of the positive integers
by three distinct colors $R$, $B$, $G$. For a color $e$ write $N_e(n)$ for the number of
$x \in \{1, \dots, n\}$ with $c(x) = e$. Assume that for every real $M$ there are arbitrarily
large $n$ with $N_e(n) - n / n_0 > M$ for all three colors $e$, that is,
$\limsup_{n \to \infty} \bigl(\min_e N_e(n) - n / n_0\bigr) = \infty$. Assume also that $R$ is
dominant: for all positive integers $i$ and all $\ell \ge 0$, if $c$ takes exactly two colors on
$\{i, i + 1, \dots, i + \ell - 1\}$, then one of them is $R$. If there are coprime positive
integers $i_1, i_2$ with $c(i_1) = c(i_2) = B$ and coprime positive integers $j_1, j_2$ with
$c(j_1) = c(j_2) = G$, then there are positive integers $x, y, z$ with $x = y + z^k$ such that
$c(x)$, $c(y)$, $c(z)$ are pairwise distinct.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 1
(`integers-2024-A105-thm-1`). -/
public theorem exists_rainbow_powDiff_of_coprime_pairs (k : ℕ) (_hk : 2 ≤ k)
    (c : ℕ → Fin 3) (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
    (hdens : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Finset.Icc 1 n).filter fun x => c x = e).card : ℝ) - n / n₀)
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (hB : ∃ i₁ i₂ : ℕ, 0 < i₁ ∧ 0 < i₂ ∧ Nat.Coprime i₁ i₂ ∧ c i₁ = B ∧ c i₂ = B)
    (hG : ∃ j₁ j₂ : ℕ, 0 < j₁ ∧ 0 < j₂ ∧ Nat.Coprime j₁ j₂ ∧ c j₁ = G ∧ c j₂ = G) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ k ∧
      c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z :=
  exists_rainbow_powDiff_of_coprime_pairs' k c n₀ hn₀ hdens R B G hRB hRG hBG hdom hB hG

end

end MetaMathlibExt
