/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Reordering.Neighbourhood
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import MathlibExt.Combinatorics.LinearHypergraph.Counting
import Mathlib.Data.Nat.Choose.Cast

/-!
# The reordering lemma (Lemma 6.2)

Lemma 6.2 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698).

An ordering of the edges of a linear hypergraph $H$ is a rank function `rk` injective on $H$, and
$d^{\preceq}(e)$ (`predDeg`) counts the neighbours of $e$ of smaller rank. Lemma 6.2 says that for
$0 < 1/r_1 \ll \tau, 1/K$ every linear hypergraph with all edges of size at least $r_1$ has an
ordering in which either every backward degree is at most $(1 - \tau) n$, or there is an edge
$e^*$ such that every later edge has backward degree at most $(1 - \tau) n$, the edges up to $e^*$
are ordered by non-increasing size, and the edges $f \preceq e^*$ with
$|f| \le (1 + 3\tau^{1/4}K^4)|e^*|$ have large volume.

## Proof

Among the orderings and edges $e^*$ satisfying (O1) and (O2), take one with the fewest edges up
to $e^*$; ordering by non-increasing size with $e^*$ last is one such pair. If $e^*$ is the first
edge, (6.2:a) holds. Otherwise minimality shows that $e^*$ and every earlier edge $e$ have more
than $(1 - \tau) n$ neighbours among the edges up to $e^*$: otherwise $e^*$ could be replaced by
its predecessor, or $e$ could be moved directly after $e^*$. Proposition 6.3 then bounds the
neighbours of $e^*$ of size above $(1 + K\sqrt\tau) r$ and, for every neighbour $e$ of $e^*$ of
size at most $(1 + K\sqrt\tau) r$, its neighbours outside $W$; double counting the pairs
$(e, f)$ with $f \in W$ disjoint from $e^*$ gives $|W| \gtrsim n^2/((1 + 3\tau^{1/4}K^4) r^2)$.

The paper's double count includes $f = e^*$ among the edges of $W \setminus N(e^*)$, for which its
bound $|N(f) \cap X| \le |f||e^*|$ fails; we count only $f \in W$ disjoint from $e^*$ and pay one
extra edge per $e \in X$.

## Main results

* `lemma_6_2`: Lemma 6.2, the statement `Lemma62Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Filter Topology

variable {V : Type*} [DecidableEq V]

section Orderings

/-- **Backward degree through the initial segment.** If `rk` is injective on $H$ and $e \in H$,
then $d^{\preceq}(e) = |N_{H_e}(e)|$ where $H_e = \{f \in H : \mathrm{rk}(f) \le
\mathrm{rk}(e)\}$. -/
private theorem predDeg_eq_card_nbrs {H : Finset (Finset V)} {rk : Finset V → ℕ}
    (hinj : Set.InjOn rk H) {e : Finset V} (he : e ∈ H) :
    predDeg H rk e = #(nbrs (H.filter fun f => rk f ≤ rk e) e) := by
  unfold predDeg
  congr 1
  ext g
  simp only [mem_filter, mem_nbrs]
  constructor
  · rintro ⟨hg, hne, hint, hlt⟩
    exact ⟨⟨hg, hlt.le⟩, hne, hint⟩
  · rintro ⟨⟨hg, hle⟩, hne, hint⟩
    exact ⟨hg, hne, hint, lt_of_le_of_ne hle fun h => hne (hinj hg he h)⟩

-- Ordering by non-increasing size: every finite hypergraph has a rank function injective on
-- its edges in which larger edges come first.
omit [DecidableEq V] in
theorem exists_rank_antitone_card [Finite V] (H : Finset (Finset V)) :
    ∃ rk : Finset V → ℕ, Set.InjOn rk H ∧ ∀ e ∈ H, ∀ f ∈ H, #e < #f → rk f < rk e := by
  classical
  have := Fintype.ofFinite V
  let M := Fintype.card (Finset V)
  let idx : Finset V → ℕ := fun f => (Fintype.equivFin (Finset V) f : ℕ)
  let N := Fintype.card V
  refine ⟨fun f => (N - #f) * M + idx f, ?_, ?_⟩
  · intro e _ f _ h
    have he : idx e < M := (Fintype.equivFin (Finset V) e).isLt
    have hf : idx f < M := (Fintype.equivFin (Finset V) f).isLt
    simp only at h
    have key : idx e = idx f := by
      rcases lt_trichotomy (N - #e) (N - #f) with hlt | heq | hgt
      · exfalso
        have : (N - #e + 1) * M ≤ (N - #f) * M := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
        nlinarith
      · rw [heq] at h
        omega
      · exfalso
        have : (N - #f + 1) * M ≤ (N - #e) * M := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
        nlinarith
    exact (Fintype.equivFin (Finset V)).injective (Fin.ext key)
  · intro e _ f _ hlt
    have he : #e ≤ N := card_le_univ e
    have hf : #f ≤ N := card_le_univ f
    have hidx : idx f < M := (Fintype.equivFin (Finset V) f).isLt
    have h1 : N - #f + 1 ≤ N - #e := by omega
    have : (N - #f + 1) * M ≤ (N - #e) * M := Nat.mul_le_mul_right _ h1
    change (N - #f) * M + idx f < (N - #e) * M + idx e
    nlinarith

/-- (O1) and (O2) of Lemma 6.2 for the ordering `rk` and the edge `e'`, with `rk` injective on
$H$. -/
private def Admissible [Fintype V] (H : Finset (Finset V)) (τ : ℝ) (rk : Finset V → ℕ)
    (e' : Finset V) : Prop :=
  Set.InjOn rk H ∧ e' ∈ H ∧
    (∀ f ∈ H, rk e' < rk f → (predDeg H rk f : ℝ) ≤ (1 - τ) * Fintype.card V) ∧
    ∀ e ∈ H, ∀ f ∈ H, rk f ≤ rk e → rk e ≤ rk e' → e.card ≤ f.card

private lemma exists_admissible [Fintype V] {H : Finset (Finset V)} (hne : H.Nonempty) (τ : ℝ) :
    ∃ rk e', Admissible H τ rk e' := by
  obtain ⟨rk, hinj, hmono⟩ := exists_rank_antitone_card H
  obtain ⟨e', he', hmax⟩ := exists_max_image H rk hne
  refine ⟨rk, e', hinj, he', fun f hf hlt => absurd (hmax f hf) (not_le.2 hlt), ?_⟩
  intro e he f hf hle _
  by_contra h
  exact absurd hle (not_le.2 (hmono f hf e he (not_le.1 h)))

/-- Replacing $e^*$ by its predecessor keeps (O1) and (O2) when $d^{\preceq}(e^*) \le
(1 - \tau) n$. -/
private lemma admissible_pred [Fintype V] {H : Finset (Finset V)} {τ : ℝ} {rk : Finset V → ℕ}
    {e' p : Finset V} (hadm : Admissible H τ rk e') (hp : p ∈ H) (hlt : rk p < rk e')
    (hpmax : ∀ g ∈ H, rk g < rk e' → rk g ≤ rk p)
    (hsmall : (predDeg H rk e' : ℝ) ≤ (1 - τ) * Fintype.card V) :
    Admissible H τ rk p ∧
      #(H.filter fun f => rk f ≤ rk p) < #(H.filter fun f => rk f ≤ rk e') := by
  obtain ⟨hinj, he', hO1, hO2⟩ := hadm
  refine ⟨⟨hinj, hp, fun f hf hpf => ?_, fun e he f hf h1 h2 => hO2 e he f hf h1 (h2.trans hlt.le)⟩,
    card_lt_card ?_⟩
  · rcases lt_trichotomy (rk f) (rk e') with h | h | h
    · exact absurd (hpmax f hf h) (not_le.2 hpf)
    · rw [hinj hf he' h]
      exact hsmall
    · exact hO1 f hf h
  · rw [ssubset_iff_of_subset fun f hf => by
      rw [mem_filter] at hf ⊢
      exact ⟨hf.1, hf.2.trans hlt.le⟩]
    exact ⟨e', mem_filter.2 ⟨he', le_rfl⟩, fun h => absurd (mem_filter.1 h).2 (not_le.2 hlt)⟩

/-- Moving an earlier edge $e$ directly after $e^*$ keeps (O1) and (O2) when $e$ has at most
$(1 - \tau) n$ neighbours up to $e^*$. -/
private lemma admissible_move [Fintype V] {H : Finset (Finset V)} {τ : ℝ} {rk rk' : Finset V → ℕ}
    {e' e : Finset V} (hadm : Admissible H τ rk e') (he : e ∈ H) (hne : e ≠ e')
    (hle : rk e ≤ rk e')
    (hrk' : ∀ f, rk' f = if f = e then 2 * rk e' + 1 else 2 * rk f)
    (hsmall : (#(nbrs (H.filter fun f => rk f ≤ rk e') e) : ℝ) ≤ (1 - τ) * Fintype.card V) :
    Admissible H τ rk' e' ∧
      #(H.filter fun f => rk' f ≤ rk' e') < #(H.filter fun f => rk f ≤ rk e') := by
  obtain ⟨hinj, he', hO1, hO2⟩ := hadm
  have hre' : rk' e' = 2 * rk e' := by simp [hrk', Ne.symm hne]
  have hre : rk' e = 2 * rk e' + 1 := by simp [hrk']
  have hrf : ∀ f, f ≠ e → rk' f = 2 * rk f := fun f hf => by simp [hrk', hf]
  refine ⟨⟨fun x hx y hy hxy => ?_, he', fun f hf hlt => ?_, fun x hx y hy h1 h2 => ?_⟩,
    card_lt_card ?_⟩
  · by_cases hxe : x = e <;> by_cases hye : y = e
    · rw [hxe, hye]
    · rw [hxe, hre, hrf y hye] at hxy
      omega
    · rw [hye, hre, hrf x hxe] at hxy
      omega
    · rw [hrf x hxe, hrf y hye] at hxy
      exact hinj hx hy (by omega)
  · by_cases hfe : f = e
    · subst hfe
      have hset : (H.filter fun g => g ≠ f ∧ (g ∩ f).Nonempty ∧ rk' g < rk' f) =
          nbrs (H.filter fun g => rk g ≤ rk e') f := by
        ext g
        simp only [mem_filter, mem_nbrs]
        constructor
        · rintro ⟨hg, hgne, hint, hlt'⟩
          rw [hrf g hgne, hre] at hlt'
          exact ⟨⟨hg, by omega⟩, hgne, hint⟩
        · rintro ⟨⟨hg, hgle⟩, hgne, hint⟩
          refine ⟨hg, hgne, hint, ?_⟩
          rw [hrf g hgne, hre]
          omega
      unfold predDeg
      rw [hset]
      exact hsmall
    · rw [hre', hrf f hfe] at hlt
      have hlt' : rk e' < rk f := by omega
      have hset : (H.filter fun g => g ≠ f ∧ (g ∩ f).Nonempty ∧ rk' g < rk' f) =
          H.filter fun g => g ≠ f ∧ (g ∩ f).Nonempty ∧ rk g < rk f := by
        refine filter_congr fun g _ => ?_
        by_cases hge : g = e
        · subst hge
          rw [hre, hrf f hfe]
          constructor
          · rintro ⟨h1, h2, -⟩
            exact ⟨h1, h2, by omega⟩
          · rintro ⟨h1, h2, -⟩
            exact ⟨h1, h2, by omega⟩
        · rw [hrf g hge, hrf f hfe]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by omega⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by omega⟩
      have := hO1 f hf hlt'
      unfold predDeg at this ⊢
      rwa [hset]
  · have hxe : x ≠ e := fun h => by
      rw [h, hre, hre'] at h2
      omega
    have hye : y ≠ e := fun h => by
      rw [h, hre, hrf x hxe] at h1
      rw [hrf x hxe, hre'] at h2
      omega
    rw [hrf x hxe, hrf y hye] at h1
    rw [hrf x hxe, hre'] at h2
    exact hO2 x hx y hy (by omega) (by omega)
  · have hsub : (H.filter fun f => rk' f ≤ rk' e') ⊆ H.filter fun f => rk f ≤ rk e' := by
      intro f hf
      rw [mem_filter] at hf ⊢
      have hfe : f ≠ e := fun h => by
        have := hf.2
        rw [h, hre, hre'] at this
        omega
      have := hf.2
      rw [hrf f hfe, hre'] at this
      exact ⟨hf.1, by omega⟩
    rw [ssubset_iff_of_subset hsub]
    refine ⟨e, mem_filter.2 ⟨he, hle⟩, fun h => ?_⟩
    have := (mem_filter.1 h).2
    rw [hre, hre'] at this
    omega

end Orderings

section Analysis

/-- The final real-number step of Lemma 6.2. -/
private lemma reorder_final {n r a t B cx X W' Wc vol : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hr : 2 ≤ r) (hrn : r ≤ n) (hcx : cx ≤ B) (hB : 0 < B)
    (hX : (a + 5 * t) * n ≤ X)
    (hsum : X * ((a + 3 * t) * n - cx * r ^ 2) ≤ W' * (B * r ^ 2))
    (hW : X + W' ≤ Wc) (hvol : Wc * (r * (r - 1)) / (n * (n - 1)) ≤ vol)
    (hQ : a ^ 2 ≤ (a + 5 * t) * (a + 3 * t) * (1 - 1 / r)) :
    a ^ 2 / B ≤ vol := by
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have h1 : (a + 5 * t) * (a + 3 * t) * n ^ 2 ≤ Wc * (B * r ^ 2) := by
    have e1 : X * (a + 3 * t) * n ≤ (X + W') * (B * r ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hcx hX0, sq_nonneg r]
    have e2 : (a + 5 * t) * n * ((a + 3 * t) * n) ≤ X * ((a + 3 * t) * n) :=
      mul_le_mul_of_nonneg_right hX (by positivity)
    have e3 : (X + W') * (B * r ^ 2) ≤ Wc * (B * r ^ 2) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    nlinarith
  have hQ0 : 0 ≤ (a + 5 * t) * (a + 3 * t) * (1 - 1 / r) := le_trans (sq_nonneg a) hQ
  have h2 : (a + 5 * t) * (a + 3 * t) * (1 - 1 / r) / B * (n * (n - 1)) ≤
      Wc * (r * (r - 1)) := by
    have e1 : (a + 5 * t) * (a + 3 * t) * (1 - 1 / r) / B * (n * (n - 1)) ≤
        (a + 5 * t) * (a + 3 * t) * (1 - 1 / r) / B * n ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg hQ0 hB.le)
    have e2 : (a + 5 * t) * (a + 3 * t) * (1 - 1 / r) / B * n ^ 2 =
        ((a + 5 * t) * (a + 3 * t) * n ^ 2) * ((1 - 1 / r) / B) := by ring
    have e3 : Wc * (r * (r - 1)) = (Wc * (B * r ^ 2)) * ((1 - 1 / r) / B) := by
      field_simp
    have hfac : 0 ≤ (1 - 1 / r) / B := by
      apply div_nonneg _ hB.le
      rw [sub_nonneg, div_le_one hr0]
      linarith
    rw [e3]
    calc _ ≤ _ := e1
      _ = _ := e2
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hfac
  have h3 : (a + 5 * t) * (a + 3 * t) * (1 - 1 / r) / B ≤ Wc * (r * (r - 1)) / (n * (n - 1)) := by
    rw [le_div_iff₀ (by positivity)]
    exact h2
  calc a ^ 2 / B ≤ (a + 5 * t) * (a + 3 * t) * (1 - 1 / r) / B :=
        div_le_div_of_nonneg_right hQ hB.le
    _ ≤ _ := h3
    _ ≤ vol := hvol

/-- The threshold on $r_1$ in Lemma 6.2, for $s = \tau^{1/4}$ and $K$. -/
private noncomputable def reorderThreshold (τ s K : ℝ) : ℝ :=
  (2 + K * s ^ 2) + (1 + 1 / (K * s ^ 2 * (s / K))) +
    (1 + K * s ^ 2 + 3 * (1 + K * s ^ 2) * (1 + K * s ^ 2 + (K * s ^ 2) ^ 2) /
      (K ^ 3 * s * (s / K))) + (1 + 3 / (s / K)) +
    ((1 - τ - 7 * (s / K)) ^ 2 + 15 * (s / K) ^ 2) / (15 * (s / K) ^ 2)

private lemma reorder_threshold_facts {τ s K r : ℝ} (hs0 : 0 < s) (hK : 1 ≤ K)
    (ha : 0 < 1 - τ - 7 * (s / K)) (hr : reorderThreshold τ s K ≤ r) :
    2 + K * s ^ 2 ≤ r ∧ 1 / ((r - 1) * (K * s ^ 2)) ≤ s / K ∧
    (1 + K * s ^ 2) * (1 + K * s ^ 2 + (K * s ^ 2) ^ 2) / ((r - 1 - K * s ^ 2) * (K ^ 3 * s)) ≤
      s / K / 3 ∧
    1 / (r - 1) ≤ s / K / 3 ∧ 1 / r ≤ s / K / 3 ∧
    (1 - τ - 7 * (s / K)) ^ 2 ≤
      (1 - τ - 7 * (s / K) + 5 * (s / K)) * (1 - τ - 7 * (s / K) + 3 * (s / K)) * (1 - 1 / r) := by
  have hK0 : 0 < K := by linarith
  have ht : 0 < s / K := div_pos hs0 hK0
  set t := s / K with ht_def
  set a := 1 - τ - 7 * t with ha_def
  set x := K * s ^ 2 with hx_def
  have hx : 0 < x := by positivity
  unfold reorderThreshold at hr
  rw [← ht_def, ← hx_def] at hr
  have p2 : 0 ≤ 1 + 1 / (x * t) := by positivity
  have p3 : 0 ≤ 1 + x + 3 * (1 + x) * (1 + x + x ^ 2) / (K ^ 3 * s * t) := by positivity
  have p4 : 0 ≤ 1 + 3 / t := by positivity
  have p6 : 0 ≤ (a ^ 2 + 15 * t ^ 2) / (15 * t ^ 2) := by positivity
  have r1 : 2 + x ≤ r := by linarith
  have r2 : 1 + 1 / (x * t) ≤ r := by linarith
  have r3 : 1 + x + 3 * (1 + x) * (1 + x + x ^ 2) / (K ^ 3 * s * t) ≤ r := by linarith
  have r4 : 1 + 3 / t ≤ r := by linarith
  have r6 : (a ^ 2 + 15 * t ^ 2) / (15 * t ^ 2) ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hrx : 0 < r - 1 - x := by linarith
  refine ⟨r1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have : 1 / (x * t) ≤ r - 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : 3 * (1 + x) * (1 + x + x ^ 2) / (K ^ 3 * s * t) ≤ r - 1 - x := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  · rw [div_le_iff₀ hr1]
    have : 3 / t ≤ r - 1 := by linarith
    rw [div_le_iff₀ ht] at this
    nlinarith
  · rw [div_le_iff₀ hr0]
    have : 3 / t ≤ r := by linarith
    rw [div_le_iff₀ ht] at this
    nlinarith
  · have h15 : a ^ 2 + 15 * t ^ 2 ≤ (a + 5 * t) * (a + 3 * t) := by nlinarith
    have hr6 : a ^ 2 + 15 * t ^ 2 ≤ r * (15 * t ^ 2) := by
      rwa [div_le_iff₀ (by positivity)] at r6
    have hfac : 0 ≤ 1 - 1 / r := by
      rw [sub_nonneg, div_le_one hr0]
      linarith
    have e : (a ^ 2 + 15 * t ^ 2) * (1 - 1 / r) =
        a ^ 2 + 15 * t ^ 2 - (a ^ 2 + 15 * t ^ 2) / r := by
      ring
    have hdiv : (a ^ 2 + 15 * t ^ 2) / r ≤ 15 * t ^ 2 := by
      rw [div_le_iff₀ hr0]
      linarith
    calc a ^ 2 ≤ (a ^ 2 + 15 * t ^ 2) * (1 - 1 / r) := by rw [e]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h15 hfac

end Analysis

/-- Two elementary inequalities between $1 + K\sqrt\tau$, $1 + K^3\tau^{1/4}$ and
$1 + 3\tau^{1/4}K^4$, with $s = \tau^{1/4}$. -/
private lemma reorder_KB {s K : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hK : 1 ≤ K) :
    1 + K * s ^ 2 ≤ 1 + 3 * s * K ^ 4 ∧ (1 + K ^ 3 * s) * (1 + K * s ^ 2) ≤ 1 + 3 * s * K ^ 4 := by
  have hK0 : 0 < K := by linarith
  have hs2 : s ^ 2 ≤ s := by
    have := pow_le_pow_of_le_one hs0.le hs1.le (by norm_num : 1 ≤ 2)
    rwa [pow_one] at this
  have hs3 : s ^ 3 ≤ s := by
    have := pow_le_pow_of_le_one hs0.le hs1.le (by norm_num : 1 ≤ 3)
    rwa [pow_one] at this
  have hK4 : K ≤ K ^ 4 := le_self_pow₀ hK (by norm_num)
  have hK34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have k1 : K * s ^ 2 ≤ K ^ 4 * s :=
    le_trans (mul_le_mul_of_nonneg_left hs2 hK0.le) (mul_le_mul_of_nonneg_right hK4 hs0.le)
  have k2 : K ^ 3 * s ≤ K ^ 4 * s := mul_le_mul_of_nonneg_right hK34 hs0.le
  have k3 : K ^ 4 * s ^ 3 ≤ K ^ 4 * s := mul_le_mul_of_nonneg_left hs3 (by positivity)
  constructor <;> nlinarith

/-- Arithmetic for the lower bound on $|X|$ in Lemma 6.2. -/
private lemma reorder_X_real {τ s K x t r n m₁ m₂ X : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hK : 1 ≤ K) (hτ : τ = s ^ 4) (hx : x = K * s ^ 2) (ht : t = s / K) (hn : 0 ≤ n)
    (hT2 : 1 / ((r - 1) * x) ≤ t) (hcov : (1 - τ) * n ≤ m₁ + m₂)
    (hm₁ : m₁ ≤ (τ + (1 + 0) * (1 + 0 * r) / (r - 1 - 0)) * (n / x)) (hm₂ : m₂ ≤ X) :
    (1 - τ - 2 * t) * n ≤ X := by
  have hK0 : 0 < K := by linarith
  have e0 : (τ + (1 + 0) * (1 + 0 * r) / (r - 1 - 0)) * (n / x) =
      τ / x * n + 1 / (r - 1) / x * n := by ring
  have hτx : τ / x ≤ t := by
    rw [hτ, hx, ht, div_le_div_iff₀ (by positivity) hK0]
    have h43 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs0.le hs1.le (by norm_num)
    have := mul_le_mul_of_nonneg_left h43 hK0.le
    linarith
  have h1 := mul_le_mul_of_nonneg_right hτx hn
  have h2 := mul_le_mul_of_nonneg_right hT2 hn
  rw [e0, div_div] at hm₁
  linarith

/-- Arithmetic for the neighbours of $e \in X$ outside $W$ in Lemma 6.2 (the bound (6.5)). -/
private lemma reorder_hQ_real {τ s K x r E n m : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hK : 1 ≤ K)
    (hτ : τ = s ^ 4) (hx : x = K * s ^ 2) (hrx : 0 < r - 1 - x) (hE : r ≤ E) (hn : 0 ≤ n)
    (hm : m ≤ (τ + (1 + x) * (1 + x * E) / (E - 1 - x)) * (n / (K ^ 3 * s))) :
    m ≤ (3 * (s / K) + (1 + x) * (1 + x + x ^ 2) / ((r - 1 - x) * (K ^ 3 * s))) * n := by
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hE1 : 0 < E - 1 - x := by linarith
  have hK3s : 0 < K ^ 3 * s := by positivity
  have hfrac : (1 + x * E) / (E - 1 - x) ≤ x + (1 + x + x ^ 2) / (r - 1 - x) := by
    rw [div_le_iff₀ hE1]
    have h1 : (1 + x + x ^ 2) ≤ (1 + x + x ^ 2) * (E - 1 - x) / (r - 1 - x) := by
      rw [le_div_iff₀ hrx]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (x + (1 + x + x ^ 2) / (r - 1 - x)) * (E - 1 - x) =
        x * (E - 1 - x) + (1 + x + x ^ 2) * (E - 1 - x) / (r - 1 - x) := by ring
    rw [h2]
    linarith
  have hstep : (1 + x) * (1 + x * E) / (E - 1 - x) ≤
      (1 + x) * (x + (1 + x + x ^ 2) / (r - 1 - x)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hstep2 : m ≤ (τ + (1 + x) * (x + (1 + x + x ^ 2) / (r - 1 - x))) * (n / (K ^ 3 * s)) :=
    hm.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have e1 : (τ + (1 + x) * (x + (1 + x + x ^ 2) / (r - 1 - x))) * (n / (K ^ 3 * s)) =
      (τ + (1 + x) * x) / (K ^ 3 * s) * n +
        (1 + x) * (1 + x + x ^ 2) / (r - 1 - x) / (K ^ 3 * s) * n := by ring
  have hτK : (τ + (1 + x) * x) / (K ^ 3 * s) ≤ 3 * (s / K) := by
    rw [div_le_iff₀ hK3s]
    have e2 : 3 * (s / K) * (K ^ 3 * s) = 3 * (K ^ 2 * s ^ 2) := by
      field_simp
    rw [e2, hτ, hx]
    have h42 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1.le (by norm_num)
    have hK21 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
    have l1 : s ^ 4 ≤ K ^ 2 * s ^ 2 := h42.trans (le_mul_of_one_le_left (by positivity) hK21)
    have l2 : K * s ^ 2 ≤ K ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hK2 (by positivity)
    have l3 : K ^ 2 * s ^ 4 ≤ K ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left h42 (by positivity)
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hτK hn
  calc m ≤ _ := hstep2
    _ = _ := e1
    _ ≤ 3 * (s / K) * n + (1 + x) * (1 + x + x ^ 2) / (r - 1 - x) / (K ^ 3 * s) * n := by
        linarith
    _ = _ := by rw [div_div]; ring

/-- Arithmetic combining the bounds for one edge $e \in X$ in Lemma 6.2 (the bound (6.6)). -/
private lemma reorder_edge_real {τ t x r n E D T Q C εb : ℝ} (hr0 : 0 < r) (hrn : r ≤ n)
    (hn : 0 ≤ n) (hD : (1 - τ) * n < D) (hsplit : D ≤ T + Q + C + 1)
    (hQ : Q ≤ (3 * t + εb) * n) (hεb : εb ≤ t / 3) (hC : C ≤ 1 / (r - 1) * n + E * r)
    (hT4 : 1 / (r - 1) ≤ t / 3) (hT5 : 1 / r ≤ t / 3) (hE : E ≤ (1 + x) * r) :
    (1 - τ - 4 * t) * n - (1 + x) * r ^ 2 ≤ T := by
  have h1 := mul_le_mul_of_nonneg_right hεb hn
  have h2 := mul_le_mul_of_nonneg_right hT4 hn
  have h3 : 1 ≤ 1 / r * n := by
    rw [one_div_mul_eq_div, le_div_iff₀ hr0]
    linarith
  have h4 := mul_le_mul_of_nonneg_right hT5 hn
  have h5 : E * r ≤ (1 + x) * r ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hE hr0.le
  linarith

/-- The lower bound (6.4) on $|X|$ in Lemma 6.2: at least $(1 - \tau - 2\tau^{1/4}/K) n$
neighbours of $e^*$ up to $e^*$ have size at most $(1 + K\sqrt\tau)|e^*|$. -/
private lemma reorder_card_X {V : Type} [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    (hP : IsLinear P) {e' : Finset V} (he'P : e' ∈ P) {r n τ s K x t : ℝ}
    (hr : (e'.card : ℝ) = r) (hn : (Fintype.card V : ℝ) = n)
    (hPsize : ∀ f ∈ P, r ≤ f.card) (hs0 : 0 < s) (hs1 : s < 1) (hK : 1 ≤ K)
    (hτ : τ = s ^ 4) (hx : x = K * s ^ 2) (ht : t = s / K) (hτ0 : 0 ≤ τ)
    (T1 : 2 + x ≤ r) (T2 : 1 / ((r - 1) * x) ≤ t)
    (hpred : (1 - τ) * n < #(nbrs P e')) :
    (1 - τ - 2 * t) * n ≤ #((nbrs P e').filter fun f => (f.card : ℝ) ≤ (1 + x) * r) := by
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hr2 : 2 ≤ r := by linarith
  have hn0 : 0 ≤ n := by rw [← hn]; exact Nat.cast_nonneg _
  have hsz0 : ∀ f ∈ P, 1 + 0 ≤ (f.card : ℝ) := fun f hf => by linarith [hPsize f hf]
  have her : 1 + 0 < (e'.card : ℝ) := by rw [hr]; linarith
  have h63 := prop_6_3 x 0 τ hx0.le le_rfl hτ0 V P hP hsz0 e' he'P her
  obtain ⟨-, h63⟩ := h63
  rw [hr, hn] at h63
  have hcov : #(nbrs P e') ≤
      #((nbrs P e').filter fun f => (1 + x) * r ≤ (f.card : ℝ)) +
      #((nbrs P e').filter fun f => (f.card : ℝ) < (1 + x) * r ∧
        r / (1 + 0) ≤ (f.card : ℝ)) := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro f hf
    have hfP := (mem_nbrs.1 hf).1
    rcases le_or_gt ((1 + x) * r) (f.card : ℝ) with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hf, h⟩)
    · exact mem_union_right _
        (mem_filter.2 ⟨hf, h, by rw [add_zero, div_one]; exact hPsize f hfP⟩)
  have hcovR : (1 - τ) * n ≤
      (#((nbrs P e').filter fun f => (1 + x) * r ≤ (f.card : ℝ)) : ℝ) +
      #((nbrs P e').filter fun f => (f.card : ℝ) < (1 + x) * r ∧
        r / (1 + 0) ≤ (f.card : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 hcov
    push_cast at this
    linarith
  have hm₂X : (#((nbrs P e').filter fun f => (f.card : ℝ) < (1 + x) * r ∧
      r / (1 + 0) ≤ (f.card : ℝ)) : ℝ) ≤
      #((nbrs P e').filter fun f => (f.card : ℝ) ≤ (1 + x) * r) := by
    exact_mod_cast card_le_card fun f hf => by
      rw [mem_filter] at hf ⊢
      exact ⟨hf.1, hf.2.1.le⟩
  exact reorder_X_real hs0 hs1 hK hτ hx ht hn0 T2 hcovR (h63 hcovR hx0) hm₂X

/-- One edge $e \in X$ has at least $(1 - \tau - 4\tau^{1/4}/K) n - (1 + K\sqrt\tau) r^2$
neighbours in $W$ that are disjoint from $e^*$ (the bound (6.6) of Lemma 6.2, corrected). -/
private lemma reorder_per_edge {V : Type} [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    (hP : IsLinear P) {e' e : Finset V} (he'P : e' ∈ P) {r n τ s K x t B : ℝ}
    (hr : (e'.card : ℝ) = r) (hn : (Fintype.card V : ℝ) = n)
    (hPsizeN : ∀ f ∈ P, e'.card ≤ f.card) (hs0 : 0 < s) (hs1 : s < 1) (hK : 1 ≤ K)
    (hτ : τ = s ^ 4) (hx : x = K * s ^ 2) (ht : t = s / K) (hB : B = 1 + 3 * s * K ^ 4)
    (hτ0 : 0 ≤ τ) (T1 : 2 + x ≤ r)
    (T3 : (1 + x) * (1 + x + x ^ 2) / ((r - 1 - x) * (K ^ 3 * s)) ≤ t / 3)
    (T4 : 1 / (r - 1) ≤ t / 3) (T5 : 1 / r ≤ t / 3)
    (heX : e ∈ (nbrs P e').filter fun f => (f.card : ℝ) ≤ (1 + x) * r)
    (hD : (1 - τ) * n < #(nbrs P e)) :
    (1 - τ - 4 * t) * n - (1 + x) * r ^ 2 ≤
      #((((P.filter fun f => (f.card : ℝ) ≤ B * r).filter fun f => Disjoint f e').filter
        fun f => f ∈ nbrs P e)) := by
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hn0 : 0 ≤ n := by rw [← hn]; exact Nat.cast_nonneg _
  have hrn : r ≤ n := by rw [← hr, ← hn]; exact_mod_cast card_le_univ e'
  have hPsize : ∀ f ∈ P, r ≤ f.card := fun f hf => by rw [← hr]; exact_mod_cast hPsizeN f hf
  obtain ⟨hKB1, hKB⟩ := reorder_KB hs0 hs1 hK
  rw [← hx, ← hB] at hKB1 hKB
  rw [mem_filter, mem_nbrs] at heX
  obtain ⟨⟨heP, hne, hint⟩, hesz⟩ := heX
  have hecard : r ≤ (e.card : ℝ) := hPsize e heP
  set W := P.filter fun f => (f.card : ℝ) ≤ B * r with hW
  -- Step B: neighbours of `e` outside `W`
  have hQ : (#(nbrs P e \ W) : ℝ) ≤
      (3 * t + (1 + x) * (1 + x + x ^ 2) / ((r - 1 - x) * (K ^ 3 * s))) * n := by
    have hsz1 : ∀ f ∈ P, 1 + x ≤ (f.card : ℝ) := fun f hf => by linarith [hPsize f hf]
    have hex : 1 + x < (e.card : ℝ) := by linarith
    have h63 := prop_6_3 (K ^ 3 * s) x τ (by positivity) hx0.le hτ0 V P hP hsz1 e heP hex
    obtain ⟨-, h63⟩ := h63
    rw [hn] at h63
    have hcov : #(nbrs P e) ≤
        #((nbrs P e).filter fun f => (1 + K ^ 3 * s) * (e.card : ℝ) ≤ (f.card : ℝ)) +
        #((nbrs P e).filter fun f => (f.card : ℝ) < (1 + K ^ 3 * s) * (e.card : ℝ) ∧
          (e.card : ℝ) / (1 + x) ≤ (f.card : ℝ)) := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro f hf
      have hfP := (mem_nbrs.1 hf).1
      rcases le_or_gt ((1 + K ^ 3 * s) * (e.card : ℝ)) (f.card : ℝ) with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hf, h⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨hf, h, ?_⟩)
        rw [div_le_iff₀ (by linarith)]
        have h1 : (1 + x) * r ≤ (1 + x) * (f.card : ℝ) :=
          mul_le_mul_of_nonneg_left (hPsize f hfP) (by linarith)
        linarith
    have hcovR : (1 - τ) * n ≤
        (#((nbrs P e).filter fun f => (1 + K ^ 3 * s) * (e.card : ℝ) ≤ (f.card : ℝ)) : ℝ) +
        #((nbrs P e).filter fun f => (f.card : ℝ) < (1 + K ^ 3 * s) * (e.card : ℝ) ∧
          (e.card : ℝ) / (1 + x) ≤ (f.card : ℝ)) := by
      have := (Nat.cast_le (α := ℝ)).2 hcov
      push_cast at this
      linarith
    have hm₁ := reorder_hQ_real hs0 hs1 hK hτ hx (by linarith) hecard hn0
      (h63 hcovR (by positivity))
    rw [← ht] at hm₁
    have hsub : nbrs P e \ W ⊆
        (nbrs P e).filter fun f => (1 + K ^ 3 * s) * (e.card : ℝ) ≤ (f.card : ℝ) := by
      intro f hf
      rw [Finset.mem_sdiff] at hf
      have hfP := (mem_nbrs.1 hf.1).1
      have hfW : ¬ (f.card : ℝ) ≤ B * r := fun h => hf.2 (mem_filter.2 ⟨hfP, h⟩)
      refine mem_filter.2 ⟨hf.1, ?_⟩
      have h1 : (1 + K ^ 3 * s) * (e.card : ℝ) ≤ (1 + K ^ 3 * s) * ((1 + x) * r) :=
        mul_le_mul_of_nonneg_left hesz (by positivity)
      have h2 : (1 + K ^ 3 * s) * ((1 + x) * r) ≤ B * r := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hKB hr0.le
      linarith [not_le.1 hfW]
    have hQ1 : (#(nbrs P e \ W) : ℝ) ≤
        #((nbrs P e).filter fun f => (1 + K ^ 3 * s) * (e.card : ℝ) ≤ (f.card : ℝ)) := by
      exact_mod_cast card_le_card hsub
    linarith
  -- Step C: common neighbours of `e` and `e'`
  have hC : (#(nbrs P e ∩ nbrs P e') : ℝ) ≤ 1 / (r - 1) * n + e.card * r := by
    obtain ⟨v, hv⟩ := hint
    have hvuniq : ∀ u ∈ e, u ∈ e' → u = v := fun u hu hu' =>
      card_le_one.1 (hP e heP e' he'P hne) u (mem_inter.2 ⟨hu, hu'⟩) v hv
    have hsplit := card_filter_add_card_filter_not (s := nbrs P e ∩ nbrs P e') (fun g => v ∈ g)
    have h1 : #((nbrs P e ∩ nbrs P e').filter fun g => v ∈ g) ≤ degree P v := by
      unfold degree
      exact card_le_card fun g hg => by
        rw [mem_filter] at hg ⊢
        exact ⟨(mem_nbrs.1 (mem_inter.1 hg.1).1).1, hg.2⟩
    have hdeg := hP.degree_mul_le (v := v) (k := e'.card) fun f hf _ => hPsizeN f hf
    have h2 : #((nbrs P e ∩ nbrs P e').filter fun g => ¬ v ∈ g) ≤ e.card * e'.card :=
      hP.card_le_mul_of_subset_nbrs_inter (filter_subset _ _) fun g hg u hu w hw huw => by
        rw [mem_filter] at hg
        rw [mem_inter] at hu hw
        subst huw
        exact hg.2 (hvuniq u hu.2 hw.2 ▸ hu.1)
    have he1 : 1 ≤ e'.card := by
      have : (1 : ℝ) ≤ e'.card := by rw [hr]; linarith
      exact_mod_cast this
    have hN1 : 1 ≤ Fintype.card V := he1.trans (card_le_univ e')
    have hdegR : (degree P v : ℝ) ≤ 1 / (r - 1) * n := by
      have h := Nat.cast_le (α := ℝ) |>.2 hdeg
      rw [Nat.cast_mul, Nat.cast_sub he1, Nat.cast_sub hN1, Nat.cast_one, hr, hn] at h
      rw [one_div_mul_eq_div, le_div_iff₀ hr1]
      linarith
    have hsplitR : (#(nbrs P e ∩ nbrs P e') : ℝ) =
        #((nbrs P e ∩ nbrs P e').filter fun g => v ∈ g) +
        #((nbrs P e ∩ nbrs P e').filter fun g => ¬ v ∈ g) := by
      exact_mod_cast hsplit.symm
    have h1R : (#((nbrs P e ∩ nbrs P e').filter fun g => v ∈ g) : ℝ) ≤ degree P v := by
      exact_mod_cast h1
    have h2R : (#((nbrs P e ∩ nbrs P e').filter fun g => ¬ v ∈ g) : ℝ) ≤ e.card * r := by
      rw [← hr]
      exact_mod_cast h2
    linarith
  -- Step D: splitting the neighbours of `e`
  have hsplit : #(nbrs P e) ≤ #((W.filter fun f => Disjoint f e').filter fun f => f ∈ nbrs P e) +
      #(nbrs P e \ W) + #(nbrs P e ∩ nbrs P e') + 1 := by
    have hsub : nbrs P e ⊆ ((W.filter fun f => Disjoint f e').filter fun f => f ∈ nbrs P e) ∪
        (nbrs P e \ W) ∪ (nbrs P e ∩ nbrs P e') ∪ {e'} := by
      intro g hg
      have hgP := (mem_nbrs.1 hg).1
      by_cases hgW : g ∈ W
      · by_cases hgd : Disjoint g e'
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.2 ⟨mem_filter.2 ⟨hgW, hgd⟩, hg⟩)))
        · by_cases hge : g = e'
          · exact mem_union_right _ (mem_singleton.2 hge)
          · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hg,
              mem_nbrs.2 ⟨hgP, hge, not_disjoint_iff_nonempty_inter.1 hgd⟩⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (Finset.mem_sdiff.2 ⟨hg, hgW⟩)))
    refine (card_le_card hsub).trans ?_
    refine (card_union_le _ _).trans ?_
    rw [card_singleton]
    refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) 1
    exact Nat.add_le_add_right (card_union_le _ _) _
  have hsplitR : (#(nbrs P e) : ℝ) ≤
      #((W.filter fun f => Disjoint f e').filter fun f => f ∈ nbrs P e) + #(nbrs P e \ W) +
      #(nbrs P e ∩ nbrs P e') + 1 := by exact_mod_cast hsplit
  exact reorder_edge_real hr0 hrn hn0 hD hsplitR hQ T3 hC T4 T5 hesz

/-- The volume bound (W2) of Lemma 6.2, for the edges `P` up to $e^*$. -/
private lemma reorder_volume {V : Type} [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    (hP : IsLinear P) {e' : Finset V} (he'P : e' ∈ P) {r n : ℝ} (hr : (e'.card : ℝ) = r)
    (hn : (Fintype.card V : ℝ) = n) (hPsizeN : ∀ f ∈ P, e'.card ≤ f.card)
    {τ s K x t B a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hK : 1 ≤ K) (hτ : τ = s ^ 4)
    (hx : x = K * s ^ 2) (ht : t = s / K) (hB : B = 1 + 3 * s * K ^ 4)
    (ha : a = 1 - τ - 7 * t) (ha0 : 0 < a) (hτ0 : 0 ≤ τ)
    (T1 : 2 + x ≤ r) (T2 : 1 / ((r - 1) * x) ≤ t)
    (T3 : (1 + x) * (1 + x + x ^ 2) / ((r - 1 - x) * (K ^ 3 * s)) ≤ t / 3)
    (T4 : 1 / (r - 1) ≤ t / 3) (T5 : 1 / r ≤ t / 3)
    (T6 : a ^ 2 ≤ (a + 5 * t) * (a + 3 * t) * (1 - 1 / r))
    (hpred : (1 - τ) * n < #(nbrs P e'))
    (hmove : ∀ e ∈ P, e ≠ e' → (1 - τ) * n < #(nbrs P e)) :
    a ^ 2 / B ≤ vol (P.filter fun f => (f.card : ℝ) ≤ B * r) := by
  have hK0 : 0 < K := by linarith
  have ht0 : 0 < t := by rw [ht]; exact div_pos hs0 hK0
  have hr0 : 0 < r := by linarith [show 0 ≤ x by rw [hx]; positivity]
  have hr2 : 2 ≤ r := by linarith [show 0 ≤ x by rw [hx]; positivity]
  have hn0 : 0 ≤ n := by rw [← hn]; exact Nat.cast_nonneg _
  have hrn : r ≤ n := by rw [← hr, ← hn]; exact_mod_cast card_le_univ e'
  have hPsize : ∀ f ∈ P, r ≤ f.card := fun f hf => by rw [← hr]; exact_mod_cast hPsizeN f hf
  obtain ⟨hxB, -⟩ := reorder_KB hs0 hs1 hK
  rw [← hx, ← hB] at hxB
  have hB0 : 0 < B := by rw [hB]; positivity
  set X := (nbrs P e').filter fun f => (f.card : ℝ) ≤ (1 + x) * r with hX
  set W := P.filter fun f => (f.card : ℝ) ≤ B * r with hW
  set W' := W.filter fun f => Disjoint f e' with hW'
  have hXbound : (a + 5 * t) * n ≤ #X := by
    have := reorder_card_X hP he'P hr hn hPsize hs0 hs1 hK hτ hx ht hτ0 T1 T2 hpred
    rw [ha]
    linarith
  have hper : ∀ e ∈ X,
      (a + 3 * t) * n - (1 + x) * r ^ 2 ≤ #(W'.filter fun f => f ∈ nbrs P e) := by
    intro e he
    have heP' := (mem_nbrs.1 (mem_filter.1 he).1)
    have := reorder_per_edge hP he'P hr hn hPsizeN hs0 hs1 hK hτ hx ht hB hτ0 T1 T3 T4 T5 he
      (hmove e heP'.1 heP'.2.1)
    rw [ha]
    linarith
  -- double counting the pairs `(e, f)` with `e ∈ X`, `f ∈ W'`, `f ∈ N(e)`
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := W')
    (r := fun e f => f ∈ nbrs P e)
  have hbelow : ∀ f ∈ W',
      (#(X.bipartiteBelow (fun e f => f ∈ nbrs P e) f) : ℝ) ≤ B * r * r := by
    intro f hf
    have hfW := (mem_filter.1 hf).1
    have hfd := (mem_filter.1 hf).2
    have hfsz := (mem_filter.1 hfW).2
    have hnat : #(X.bipartiteBelow (fun e f => f ∈ nbrs P e) f) ≤ f.card * e'.card := by
      refine hP.card_le_mul_of_subset_nbrs_inter (fun g hg => ?_) fun g _ u hu w hw huw => ?_
      · rw [mem_bipartiteBelow] at hg
        have hgX := mem_filter.1 hg.1
        have hgn := mem_nbrs.1 hgX.1
        have hfn := mem_nbrs.1 hg.2
        refine mem_inter.2 ⟨mem_nbrs.2 ⟨hgn.1, Ne.symm hfn.2.1, ?_⟩, hgX.1⟩
        rw [inter_comm]
        exact hfn.2.2
      · rw [mem_inter] at hu hw
        subst huw
        exact disjoint_left.1 hfd hu.2 hw.2
    have : (#(X.bipartiteBelow (fun e f => f ∈ nbrs P e) f) : ℝ) ≤ f.card * r := by
      rw [← hr]
      exact_mod_cast hnat
    exact this.trans (mul_le_mul_of_nonneg_right hfsz hr0.le)
  have hsum : (#X : ℝ) * ((a + 3 * t) * n - (1 + x) * r ^ 2) ≤ #W' * (B * r ^ 2) := by
    have hlow : (#X : ℝ) * ((a + 3 * t) * n - (1 + x) * r ^ 2) ≤
        ∑ e ∈ X, (#(W'.bipartiteAbove (fun e f => f ∈ nbrs P e) e) : ℝ) := by
      have := card_nsmul_le_sum X
        (fun e => (#(W'.bipartiteAbove (fun e f => f ∈ nbrs P e) e) : ℝ))
        ((a + 3 * t) * n - (1 + x) * r ^ 2) fun e he => hper e he
      rwa [nsmul_eq_mul] at this
    have hhigh : ∑ f ∈ W', (#(X.bipartiteBelow (fun e f => f ∈ nbrs P e) f) : ℝ) ≤
        #W' * (B * r ^ 2) := by
      have := sum_le_card_nsmul W'
        (fun f => (#(X.bipartiteBelow (fun e f => f ∈ nbrs P e) f) : ℝ)) (B * r * r) hbelow
      rw [nsmul_eq_mul] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    have hdcR : ∑ e ∈ X, (#(W'.bipartiteAbove (fun e f => f ∈ nbrs P e) e) : ℝ) =
        ∑ f ∈ W', (#(X.bipartiteBelow (fun e f => f ∈ nbrs P e) f) : ℝ) := by
      exact_mod_cast hdc
    linarith
  -- `X` and `W'` are disjoint parts of `W`
  have hXW : (#X : ℝ) + #W' ≤ #W := by
    have hdisj : Disjoint X W' := disjoint_left.2 fun g hgX hgW' => by
      have hgint := (mem_nbrs.1 (mem_filter.1 hgX).1).2.2
      exact not_disjoint_iff_nonempty_inter.2 hgint (mem_filter.1 hgW').2
    have hsub : X ∪ W' ⊆ W := union_subset (fun g hg => by
        have hgX := mem_filter.1 hg
        exact mem_filter.2 ⟨(mem_nbrs.1 hgX.1).1,
          hgX.2.trans (mul_le_mul_of_nonneg_right hxB hr0.le)⟩) (filter_subset _ _)
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at this
    exact_mod_cast this
  -- the volume of `W`
  have hvol : (#W : ℝ) * (r * (r - 1)) / (n * (n - 1)) ≤ vol W := by
    unfold vol
    rw [Nat.cast_choose_two, hn]
    have hS : (#W : ℝ) * (r * (r - 1) / 2) ≤ ∑ f ∈ W, ((f.card.choose 2 : ℕ) : ℝ) := by
      have := card_nsmul_le_sum W (fun f => ((f.card.choose 2 : ℕ) : ℝ)) (r * (r - 1) / 2)
        fun f hf => by
          have hfr : r ≤ f.card := hPsize f (mem_filter.1 hf).1
          rw [Nat.cast_choose_two]
          nlinarith
      rwa [nsmul_eq_mul] at this
    have hn1 : 0 < n - 1 := by linarith
    have e : (#W : ℝ) * (r * (r - 1)) / (n * (n - 1)) =
        (#W : ℝ) * (r * (r - 1) / 2) / (n * (n - 1) / 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hS (by positivity)
  exact reorder_final ht0 ha0 hr2 hrn hxB hB0 hXbound hsum hXW hvol T6

/-- The core of Lemma 6.2 with $s = \tau^{1/4}$ written explicitly. -/
private theorem reorder_core {τ s K : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hτ : τ = s ^ 4)
    (hK : 1 ≤ K) (ha : 0 < 1 - τ - 7 * s / K) {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hH : IsLinear H) (r₁ : ℕ) (hr₁ : reorderThreshold τ s K ≤ r₁)
    (hsize : ∀ e ∈ H, r₁ ≤ e.card) :
    ∃ rk : Finset V → ℕ, Set.InjOn rk H ∧
      ((∀ e ∈ H, (predDeg H rk e : ℝ) ≤ (1 - τ) * Fintype.card V) ∨
       ∃ e' ∈ H,
         (∀ e ∈ H.filter (fun f => rk f ≤ rk e' ∧ (f.card : ℝ) ≤ (1 + 3 * s * K ^ 4) * e'.card),
           ∀ f ∈ H.filter (fun f => rk f ≤ rk e' ∧ (f.card : ℝ) ≤ (1 + 3 * s * K ^ 4) * e'.card),
           (e.card : ℝ) ≤ (1 + 3 * s * K ^ 4) * f.card) ∧
         (1 - τ - 7 * s / K) ^ 2 / (1 + 3 * s * K ^ 4) ≤
           vol (H.filter fun f => rk f ≤ rk e' ∧ (f.card : ℝ) ≤ (1 + 3 * s * K ^ 4) * e'.card) ∧
         (∀ f ∈ H, rk e' < rk f → (predDeg H rk f : ℝ) ≤ (1 - τ) * Fintype.card V) ∧
         ∀ e ∈ H, ∀ f ∈ H, rk f ≤ rk e → rk e ≤ rk e' → e.card ≤ f.card) := by
  classical
  have hK0 : 0 < K := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ < 1 := by rw [hτ]; exact pow_lt_one₀ hs0.le hs1 (by norm_num)
  rcases H.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, by simp, Or.inl fun e he => absurd he (notMem_empty e)⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hex : ∃ k, ∃ rk e', Admissible H τ rk e' ∧ #(H.filter fun f => rk f ≤ rk e') = k := by
    obtain ⟨rk, e', h⟩ := exists_admissible hne τ
    exact ⟨_, rk, e', h, rfl⟩
  obtain ⟨rk, e', hadm, hk⟩ := Nat.find_spec hex
  have hmin : ∀ rk₂ e₂, Admissible H τ rk₂ e₂ →
      Nat.find hex ≤ #(H.filter fun f => rk₂ f ≤ rk₂ e₂) :=
    fun rk₂ e₂ h => Nat.find_min' hex ⟨rk₂, e₂, h, rfl⟩
  obtain ⟨hinj, he', hO1, hO2⟩ := hadm
  refine ⟨rk, hinj, ?_⟩
  by_cases hfirst : ∀ g ∈ H, rk e' ≤ rk g
  · left
    intro e he
    rcases lt_or_ge (rk e') (rk e) with h | h
    · exact hO1 e he h
    · rw [hinj he he' (le_antisymm h (hfirst e he))]
      have : predDeg H rk e' = 0 := by
        unfold predDeg
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro g hg ⟨-, -, hlt⟩
        exact absurd (hfirst g hg) (not_le.2 hlt)
      rw [this, Nat.cast_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  right
  simp only [not_forall, not_le] at hfirst
  -- the predecessor of `e'`
  have hpred : (1 - τ) * n < predDeg H rk e' := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨g₀, hg₀, hg₀lt⟩ := hfirst
    have hS : (H.filter fun g => rk g < rk e').Nonempty := ⟨g₀, mem_filter.2 ⟨hg₀, hg₀lt⟩⟩
    obtain ⟨p, hp, hpmax⟩ := exists_max_image _ rk hS
    rw [mem_filter] at hp
    obtain ⟨hadm', hlt'⟩ := admissible_pred ⟨hinj, he', hO1, hO2⟩ hp.1 hp.2
      (fun g hg hglt => hpmax g (mem_filter.2 ⟨hg, hglt⟩)) hcon
    have := hmin rk p hadm'
    omega
  -- moving an earlier edge after `e'`
  have hmove : ∀ e ∈ H, e ≠ e' → rk e ≤ rk e' →
      (1 - τ) * n < #(nbrs (H.filter fun f => rk f ≤ rk e') e) := by
    intro e he hne hle
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨hadm', hlt'⟩ := admissible_move (rk' := fun f => if f = e then 2 * rk e' + 1
      else 2 * rk f) ⟨hinj, he', hO1, hO2⟩ he hne hle (fun f => rfl) hcon
    have := hmin _ e' hadm'
    omega
  have hrr₁ : (r₁ : ℝ) ≤ e'.card := by exact_mod_cast hsize e' he'
  have ha'' : 0 < 1 - τ - 7 * (s / K) := by rw [← mul_div_assoc]; exact ha
  obtain ⟨T1, T2, T3, T4, T5, T6⟩ :=
    reorder_threshold_facts (r := (e'.card : ℝ)) hs0 hK ha'' (hr₁.trans hrr₁)
  refine ⟨e', he', ?_, ?_, hO1, hO2⟩
  · intro e he f hf
    rw [mem_filter] at he hf
    have h1 : (e'.card : ℝ) ≤ f.card := by exact_mod_cast hO2 e' he' f hf.1 hf.2.1 le_rfl
    have hB : 0 ≤ 1 + 3 * s * K ^ 4 := by positivity
    exact he.2.2.trans (mul_le_mul_of_nonneg_left h1 hB)
  -- the volume bound
  have hPsizeN : ∀ f ∈ H.filter (fun f => rk f ≤ rk e'), e'.card ≤ f.card := fun f hf =>
    hO2 e' he' f (mem_filter.1 hf).1 (mem_filter.1 hf).2 le_rfl
  have hvol := reorder_volume (P := H.filter fun f => rk f ≤ rk e')
    (hH.mono (filter_subset _ _)) (mem_filter.2 ⟨he', le_rfl⟩) rfl rfl
    hPsizeN hs0 hs1 hK hτ rfl rfl rfl rfl ha'' hτ0.le T1 T2 T3 T4 T5 T6
    (by rw [← predDeg_eq_card_nbrs hinj he']; exact hpred)
    (fun e he hne => hmove e (mem_filter.1 he).1 hne (mem_filter.1 he).2)
  rw [filter_filter] at hvol
  rw [show 1 - τ - 7 * s / K = 1 - τ - 7 * (s / K) by rw [mul_div_assoc]]
  exact hvol

/-- **Reordering lemma.** Let $\tau, K$ be real numbers with $0 < \tau < 1$, $K \ge 1$ and
$1 - \tau - 7\tau^{1/4}/K > 0$, and write $B = 1 + 3\tau^{1/4}K^4$. For every sufficiently
large integer $r_1$ the following holds. Let $H$ be a linear hypergraph (any two distinct edges
share at most one vertex) on a finite set of $n$ vertices, all of whose edges have at least $r_1$
vertices. Then there is a linear order $\preceq$ of the edges of $H$, given by a map from vertex
sets to $\mathbb N$ that is injective on $H$, such that one of the following holds, where the
backward degree $d^{\preceq}(f)$ of an edge $f$ is the number of edges $g \ne f$ of $H$ with
$g \cap f \ne \emptyset$ and $g \prec f$:
(6.2:a) $d^{\preceq}(e) \le (1 - \tau) n$ for every $e \in H$; or
(6.2:b) there is an edge $e^* \in H$ such that the set
$W = \{f \in H : f \preceq e^*,\ |f| \le B |e^*|\}$ satisfies
(W1) $|e| \le B |f|$ for all $e, f \in W$,
(W2) $\mathrm{vol}(W) \ge (1 - \tau - 7\tau^{1/4}/K)^2 / B$, where
$\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} / \binom{n}{2}$ (read as $0$ when $n \le 1$),
(O1) $d^{\preceq}(f) \le (1 - \tau) n$ for every $f \in H$ with $e^* \prec f$, and
(O2) $|f| \ge |e|$ for all $e, f \in H$ with $f \preceq e \preceq e^*$.
If $H$ is empty, (6.2:a) holds vacuously.

The paper asserts only that some $W \subseteq H$ with last edge $e^*$ satisfies (W1) and (W2);
here $W$ is the explicit set its proof constructs, which implies the paper's form.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 6.2. -/
theorem lemma_6_2 : Lemma62Statement := by
  intro τ K hτ0 hτ1 hK ha
  set s := τ ^ (1 / 4 : ℝ) with hs_def
  have hs0 : 0 < s := Real.rpow_pos_of_pos hτ0 _
  have hs1 : s < 1 := Real.rpow_lt_one hτ0.le hτ1 (by norm_num)
  have hτs : τ = s ^ 4 := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
    norm_num
  filter_upwards [eventually_ge_atTop ⌈reorderThreshold τ s K⌉₊] with r₁ hr₁ V _ _ H hH hsize
  have hR : reorderThreshold τ s K ≤ r₁ := (Nat.le_ceil _).trans (by exact_mod_cast hr₁)
  exact reorder_core hs0 hs1 hτs hK ha H hH r₁ hR hsize

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
