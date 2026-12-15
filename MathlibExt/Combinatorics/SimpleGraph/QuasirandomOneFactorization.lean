/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomOneFactorization.Completion
public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomOneFactorization.Bipartition
public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomClassOne.ShanStatement
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One-factorizations of regular lower-regular graphs

Theorem 3.3 of S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B
157 (2022), 429–450, for graphs: for all $0 < \alpha \le p < 1$, all sufficiently small
$\eta > 0$ and all $0 < \varepsilon \le \eta$, every $d$-regular lower $(p, \varepsilon)$-regular
graph on $N$ vertices with $N$ even, $N$ large and $d \ge \alpha N$ has a proper edge colouring
with $d$ colours.

The constants are explicit: $\eta \le \alpha^4 / 100000$ and
$N \ge 100000 / \alpha^4 + 128 / \eta^4$ suffice. The proof chooses a balanced bipartition with
degree discrepancy below $\eta N$ (`exists_balanced_bipartition`) and feeds natural-number
parameters of order $\eta N$, $\alpha^3 N / 1000$, $\alpha N / 4$ and $\alpha N / 8$ to
`exists_isProperSym2Coloring_of_parameters`.

## Main results

* `exists_isProperSym2Coloring_of_lowerRegular`: the theorem for a `SimpleGraph`, with explicit
  constants.
* `ErdosFaberLovasz.shan_thm_3_3`: `ShanThm33Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.QuasirandomOneFactorization

open Finset
open MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted (IsProperSym2Coloring)

variable {V : Type*} [Fintype V]

private theorem natCast_div_le_of_le {X T : ℕ} {b : ℝ} (hT : (0 : ℝ) < T)
    (h : (X : ℝ) ≤ b * T) : ((X / T : ℕ) : ℝ) ≤ b :=
  Nat.cast_div_le.trans ((div_le_iff₀ hT).mpr h)

private theorem le_mul_div_add_one (X K : ℕ) (hK : 0 < K) : X ≤ K * (X / K + 1) := by
  have h1 := Nat.div_add_mod X K
  have h2 := Nat.mod_lt X hK
  rw [mul_add, mul_one]
  omega

/-- The edge budget $X \le N(\eta N + 2)$ is small against $T \ge \alpha^3 N / 1000$. -/
private theorem le_mul_of_le_aux {α η n T X : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hηα : η ≤ α ^ 4 / 100000) (hNa : 100000 ≤ α ^ 4 * n) (hT : α ^ 3 / 1000 * n ≤ T)
    (hX : X ≤ n * (η * n + 2)) : X ≤ α * n / 30 * T := by
  have h1 : η * n ≤ α ^ 4 * n / 100000 := by
    have := mul_le_mul_of_nonneg_right hηα hn.le
    have e : α ^ 4 / 100000 * n = α ^ 4 * n / 100000 := by ring
    linarith
  have h2 : η * n + 2 ≤ 3 * (α ^ 4 * n) / 100000 := by linarith
  have h3 : X ≤ n * (3 * (α ^ 4 * n) / 100000) :=
    le_trans hX (mul_le_mul_of_nonneg_left h2 hn.le)
  have h4 : n * (α ^ 4 * n) / 30000 ≤ α * n / 30 * T := by
    have e : n * (α ^ 4 * n) / 30000 = α * n / 30 * (α ^ 3 / 1000 * n) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h5 : 0 ≤ n * (α ^ 4 * n) := by positivity
  have e : n * (3 * (α ^ 4 * n) / 100000) = 3 * (n * (α ^ 4 * n)) / 100000 := by ring
  linarith

/-- The edge budget $X \le N(\eta N + 2)$ is small against $K_0 \ge \alpha N / 4$. -/
private theorem le_mul_of_le_aux' {α η n K X : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hηn2 : η * n ≤ α ^ 2 * n / 100000) (hα2n : 100000 ≤ α ^ 2 * n) (hK : α * n / 4 ≤ K)
    (hX : X ≤ n * (η * n + 2)) : X ≤ α * n / 1000 * K := by
  have h2 : η * n + 2 ≤ 3 * (α ^ 2 * n) / 100000 := by linarith
  have h3 : X ≤ n * (3 * (α ^ 2 * n) / 100000) :=
    le_trans hX (mul_le_mul_of_nonneg_left h2 hn.le)
  have h4 : n * (α ^ 2 * n) / 4000 ≤ α * n / 1000 * K := by
    have e : n * (α ^ 2 * n) / 4000 = α * n / 1000 * (α * n / 4) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have h5 : 0 ≤ n * (α ^ 2 * n) := by positivity
  have e : n * (3 * (α ^ 2 * n) / 100000) = 3 * (n * (α ^ 2 * n)) / 100000 := by ring
  linarith

omit [Fintype V] in
/-- The density hypotheses of `exists_isProperSym2Coloring_of_parameters` from lower
regularity. -/
private theorem lt_card_of_lowerRegular {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {p α ε n a : ℝ} {S S' : Finset V} {m : ℕ} (hpε : α / 2 ≤ p - ε) (hα : 0 < α)
    (hS : α * n / a ≤ S.card) (hS' : α * n / a ≤ S'.card) (ha : 0 < a) (hn : 0 < n)
    (hm : (m : ℝ) < α / 2 * (α * n / a))
    (hlo : (p - ε) * S.card * S'.card ≤ (((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card : ℝ)) :
    m * S'.card < ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card := by
  have hS'pos : (0 : ℝ) < S'.card := lt_of_lt_of_le (by positivity) hS'
  have h1 : α / 2 * (α * n / a) ≤ (p - ε) * S.card :=
    mul_le_mul hpε hS (by positivity) (by linarith)
  have : (m : ℝ) * S'.card < (((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card : ℝ) := by
    calc (m : ℝ) * S'.card < (p - ε) * S.card * S'.card :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hm h1) hS'pos
      _ ≤ _ := hlo
  exact_mod_cast this

/-- **One-factorizations of regular lower-regular graphs, explicit constants.** Let
$p, \alpha, \eta, \varepsilon$ be real numbers with $0 < \alpha \le 1$, $\alpha \le p$,
$0 < \eta \le \alpha^4 / 100000$ and $\varepsilon \le \eta$. Let $G$ be a simple graph on a
finite vertex set $V$ with $N = |V|$ even and $N \ge 100000 / \alpha^4 + 128 / \eta^4$, in which
every vertex has degree $d$, where $d \ge \alpha N$. Suppose that
$e_G(S, T) \ge (p - \varepsilon)|S||T|$ for all disjoint $S, T \subseteq V$ with
$|S| \ge \varepsilon N$ and $|T| \ge \varepsilon N$, where $e_G(S, T)$ is the number of pairs
$(s, t) \in S \times T$ with $s$ adjacent to $t$. Then $G$ has a proper edge colouring with $d$
colours: a map $c$ from the unordered pairs of vertices to $\{0, \dots, d-1\}$ with
$c(\{x, y\}) \ne c(\{x, z\})$ whenever $y \ne z$ are both neighbours of $x$.

Source: S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B 157
(2022), 429–450, Theorem 3.3, graph case.
-/
theorem exists_isProperSym2Coloring_of_lowerRegular {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {p α η ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hαp : α ≤ p) (hη : 0 < η)
    (hηα : η ≤ α ^ 4 / 100000) (hεη : ε ≤ η) (hN : Even (Fintype.card V))
    (hlarge : 100000 / α ^ 4 + 128 / η ^ 4 ≤ Fintype.card V)
    (hlow : ∀ S T : Finset V, Disjoint S T → ε * Fintype.card V ≤ S.card →
      ε * Fintype.card V ≤ T.card →
      (p - ε) * S.card * T.card ≤ (((S ×ˢ T).filter fun q => G.Adj q.1 q.2).card : ℝ))
    {d : ℕ} (hreg : ∀ v, G.degree v = d) (hd : α * Fintype.card V ≤ d) :
    ∃ c : Sym2 V → Fin d, IsProperSym2Coloring G c := by
  classical
  -- basic real facts
  have hα4 : 0 < α ^ 4 := by positivity
  have hη4 : 0 < η ^ 4 := by positivity
  have hNa : 100000 ≤ α ^ 4 * Fintype.card V := by
    have h1 : 100000 / α ^ 4 ≤ (Fintype.card V : ℝ) :=
      le_trans (le_add_of_nonneg_right (by positivity)) hlarge
    rw [div_le_iff₀ hα4, mul_comm] at h1
    exact h1
  have hNb : 128 < η ^ 4 * Fintype.card V := by
    have h1 : 128 / η ^ 4 < (Fintype.card V : ℝ) :=
      lt_of_lt_of_le (lt_add_of_pos_left _ (by positivity)) hlarge
    rw [div_lt_iff₀ hη4, mul_comm] at h1
    exact h1
  obtain ⟨A, hA2, hAd⟩ := exists_balanced_bipartition G hN hη hNb
  obtain ⟨n, hn⟩ : ∃ x : ℝ, x = Fintype.card V := ⟨_, rfl⟩
  rw [← hn] at hNa hlow hd hAd
  have hα2 : α ^ 2 ≤ α := by
    have := pow_le_pow_of_le_one hα.le hα1 (show 1 ≤ 2 by norm_num)
    simpa using this
  have hα3 : α ^ 3 ≤ α ^ 2 := pow_le_pow_of_le_one hα.le hα1 (by norm_num)
  have hα4' : α ^ 4 ≤ α ^ 3 := pow_le_pow_of_le_one hα.le hα1 (by norm_num)
  have hn0 : 0 < n := pos_of_mul_pos_right (by linarith : 0 < α ^ 4 * n) hα4.le
  have hα4n : α ^ 4 * n ≤ α ^ 2 * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have hα2n' : α ^ 2 * n ≤ α * n := mul_le_mul_of_nonneg_right hα2 hn0.le
  have hα3n2 : α ^ 3 * n ≤ α ^ 2 * n := mul_le_mul_of_nonneg_right hα3 hn0.le
  have hα2n : 100000 ≤ α ^ 2 * n := by linarith
  have hαn : 100000 ≤ α * n := by linarith
  have hηn2 : η * n ≤ α ^ 2 * n / 100000 := by
    have : η ≤ α ^ 2 / 100000 := by linarith
    have h := mul_le_mul_of_nonneg_right this hn0.le
    have e : α ^ 2 / 100000 * n = α ^ 2 * n / 100000 := by ring
    linarith
  have hηn : η * n ≤ α * n / 100000 := by linarith
  have hεn : ε * n ≤ η * n := mul_le_mul_of_nonneg_right hεη hn0.le
  have hpε : α / 2 ≤ p - ε := by linarith
  have hA : A.card = Aᶜ.card := by
    have := card_compl A
    omega
  -- the parameters
  obtain ⟨D0, hD0⟩ : ∃ m : ℕ, m = ⌈η * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ m : ℕ, m = ⌈α ^ 3 / 1000 * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ m : ℕ, m = Fintype.card V * (D0 + 1) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ m : ℕ, m = (d - D0) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ m : ℕ, m = X / T + 1 := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ m : ℕ, m = X / K0 + 5 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ m : ℕ, m = ⌈α * n / 4⌉₊ := ⟨_, rfl⟩
  obtain ⟨δ0, hδ0⟩ : ∃ m : ℕ, m = ⌈α * n / 8⌉₊ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ m : ℕ, m = 2 * (X / 2 / (T + 1) + 1) := ⟨_, rfl⟩
  have hD0r : η * n ≤ D0 := hD0 ▸ Nat.le_ceil _
  have hD0r' : (D0 : ℝ) < η * n + 1 := hD0 ▸ Nat.ceil_lt_add_one (by positivity)
  have hTr : α ^ 3 / 1000 * n ≤ T := hT ▸ Nat.le_ceil _
  have hTr' : (T : ℝ) < α ^ 3 / 1000 * n + 1 := hT ▸ Nat.ceil_lt_add_one (by positivity)
  have hLr : α * n / 4 ≤ L := hL ▸ Nat.le_ceil _
  have hLr' : (L : ℝ) < α * n / 4 + 1 := hL ▸ Nat.ceil_lt_add_one (by positivity)
  have hδ0r : α * n / 8 ≤ δ0 := hδ0 ▸ Nat.le_ceil _
  have hδ0r' : (δ0 : ℝ) < α * n / 8 + 1 := hδ0 ▸ Nat.ceil_lt_add_one (by positivity)
  have hα3n : α ^ 3 / 1000 * n ≤ α ^ 2 * n / 1000 := by
    have e : α ^ 3 / 1000 * n = α ^ 3 * n / 1000 := by ring
    linarith
  have hTposr : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hTr
  have hTpos : 0 < T := by exact_mod_cast hTposr
  have hD0d : D0 + 2 * T + 4 ≤ d := by
    have : (D0 : ℝ) + 2 * T + 4 ≤ d := by linarith
    exact_mod_cast this
  have hK0r : ((d : ℝ) - D0 - 1) / 2 ≤ K0 := by
    have h1 : d - D0 ≤ 2 * K0 + 1 := by omega
    have h2 : ((d - D0 : ℕ) : ℝ) = d - D0 := by
      rw [Nat.cast_sub (by omega)]
    have h3 : ((d - D0 : ℕ) : ℝ) ≤ 2 * K0 + 1 := by exact_mod_cast h1
    linarith
  have hK0big : α * n / 4 ≤ K0 := by linarith
  have hK0posr : (0 : ℝ) < K0 := lt_of_lt_of_le (by positivity) hK0big
  have hK0pos : 0 < K0 := by exact_mod_cast hK0posr
  have hXr : (X : ℝ) ≤ n * (η * n + 2) := by
    rw [hX]
    push_cast
    rw [← hn]
    have : (D0 : ℝ) + 1 ≤ η * n + 2 := by linarith
    exact mul_le_mul_of_nonneg_left this hn0.le
  have hXT : (X : ℝ) ≤ α * n / 30 * T := le_mul_of_le_aux hα hn0 hηα hNa hTr hXr
  have hXK : (X : ℝ) ≤ α * n / 1000 * K0 := le_mul_of_le_aux' hα hn0 hηn2 hα2n hK0big hXr
  have hQr : (Q : ℝ) ≤ α * n / 30 + 1 := by
    rw [hQ]
    push_cast
    have := natCast_div_le_of_le hTposr hXT
    linarith
  have hU1r : (U1 : ℝ) ≤ α * n / 1000 + 5 := by
    rw [hU1]
    push_cast
    have := natCast_div_le_of_le hK0posr hXK
    linarith
  have hsr : (s : ℝ) ≤ α * n / 30 + 2 := by
    rw [hs]
    push_cast
    have hX2 : ((X / 2 : ℕ) : ℝ) ≤ α * n / 60 * ((T + 1 : ℕ) : ℝ) := by
      have h1 : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := Nat.cast_div_le
      have e : α * n / 30 * T = 2 * (α * n / 60 * T) := by ring
      have h3 : α * n / 60 * T ≤ α * n / 60 * ((T + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
      linarith
    have := natCast_div_le_of_le (by positivity) hX2
    linarith
  have hdisjAc : ∀ {S S' : Finset V}, S ⊆ A → S' ⊆ Aᶜ → Disjoint S S' := by
    intro S S' hS hS'
    rw [disjoint_left]
    intro v hv hv'
    exact mem_compl.mp (hS' hv') (hS hv)
  refine exists_isProperSym2Coloring_of_parameters (A := A) (D0 := D0) (T := T) (Q := Q)
    (U1 := U1) (L := L) (δ0 := δ0) (s := s) ?_ hreg hA ?_ hTpos ?_
    (by rw [hU1]; generalize X / K0 = q; omega) ?_ ?_
    (le_of_eq (by rw [hs, hX])) ?_ (by omega) ?_ ?_
  · have : (0 : ℝ) < d := by linarith
    exact_mod_cast this
  · intro v
    have hv := hAd v
    rw [abs_lt] at hv
    by_cases hvA : v ∈ A
    · have e1 : (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A)) =
          univ.filter fun w => G.Adj v w ∧ w ∈ A := by
        ext w
        simp [hvA]
      have e2 : (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)) =
          univ.filter fun w => G.Adj v w ∧ w ∉ A := by
        ext w
        simp [hvA]
      rw [e1, e2]
      constructor
      · have : ((univ.filter fun w => G.Adj v w ∧ w ∈ A).card : ℝ) ≤
            (univ.filter fun w => G.Adj v w ∧ w ∉ A).card + D0 := by linarith
        exact_mod_cast this
      · have : ((univ.filter fun w => G.Adj v w ∧ w ∉ A).card : ℝ) ≤
            (univ.filter fun w => G.Adj v w ∧ w ∈ A).card + D0 := by linarith
        exact_mod_cast this
    · have e1 : (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A)) =
          univ.filter fun w => G.Adj v w ∧ w ∉ A := by
        ext w
        simp [hvA]
      have e2 : (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)) =
          univ.filter fun w => G.Adj v w ∧ w ∈ A := by
        ext w
        simp [hvA]
      rw [e1, e2]
      constructor
      · have : ((univ.filter fun w => G.Adj v w ∧ w ∉ A).card : ℝ) ≤
            (univ.filter fun w => G.Adj v w ∧ w ∈ A).card + D0 := by linarith
        exact_mod_cast this
      · have : ((univ.filter fun w => G.Adj v w ∧ w ∈ A).card : ℝ) ≤
            (univ.filter fun w => G.Adj v w ∧ w ∉ A).card + D0 := by linarith
        exact_mod_cast this
  · rw [← hX, hQ]
    exact le_mul_div_add_one X T hTpos
  · have h1 := le_mul_div_add_one X K0 hK0pos
    have h2 : 2 * (A.card * (D0 + 1)) = X := by
      rw [hX, ← hA2]
      ring
    rw [h2, ← hK0]
    have h3 : U1 - 4 = X / K0 + 1 := by
      rw [hU1]
      generalize X / K0 = q
      omega
    rw [h3]
    exact h1
  · rw [← hK0]
    have : (D0 : ℝ) + 1 + T + 3 * U1 + 2 * Q + L ≤ K0 := by linarith
    exact_mod_cast this
  · rw [← hK0]
    have : (δ0 : ℝ) + (D0 + 1 + 2 * T + 1) + s ≤ K0 := by linarith
    exact_mod_cast this
  · intro S hS S' hS' hLS hLS'
    have hSr : α * n / 4 ≤ S.card := le_trans hLr (by exact_mod_cast hLS)
    have hS'r : α * n / 4 ≤ S'.card := le_trans hLr (by exact_mod_cast hLS')
    have hlo := hlow S S' (hdisjAc hS hS') (by linarith) (by linarith)
    have hlo' : (p - ε) * S'.card * S.card ≤
        (((S' ×ˢ S).filter fun q => G.Adj q.1 q.2).card : ℝ) := by
      have hsw : ((S' ×ˢ S).filter fun q => G.Adj q.1 q.2).card =
          ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card := by
        refine card_bij (fun q _ => q.swap) (fun q hq => ?_) (fun q _ q' _ h => ?_)
          (fun q hq => ⟨q.swap, ?_, Prod.swap_swap q⟩)
        · simp only [mem_filter, mem_product] at hq ⊢
          exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
        · simpa using h
        · simp only [mem_filter, mem_product] at hq ⊢
          exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
      rw [hsw]
      linarith
    have hm : ((D0 + 1 + T : ℕ) : ℝ) < α / 2 * (α * n / 4) := by
      push_cast
      have e : α / 2 * (α * n / 4) = α ^ 2 * n / 8 := by ring
      linarith
    have := lt_card_of_lowerRegular hpε hα hS'r hSr (by norm_num) hn0 hm hlo'
    have hsw : ((S' ×ˢ S).filter fun q => G.Adj q.1 q.2).card =
        ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card := by
      refine card_bij (fun q _ => q.swap) (fun q hq => ?_) (fun q _ q' _ h => ?_)
        (fun q hq => ⟨q.swap, ?_, Prod.swap_swap q⟩)
      · simp only [mem_filter, mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
      · simpa using h
      · simp only [mem_filter, mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
    rw [hsw] at this
    exact this
  · intro S hS S' hS' hLS hLS'
    have hSr : α * n / 8 ≤ S.card := by
      have : (δ0 : ℝ) < S.card := by exact_mod_cast hLS
      linarith
    have hS'r : α * n / 8 ≤ S'.card := by
      have : (δ0 : ℝ) < S'.card := by exact_mod_cast hLS'
      linarith
    have hlo := hlow S S' (hdisjAc hS hS') (by linarith) (by linarith)
    have hm : ((D0 + 1 + 2 * T + 1 : ℕ) : ℝ) < α / 2 * (α * n / 8) := by
      push_cast
      have e : α / 2 * (α * n / 8) = α ^ 2 * n / 16 := by ring
      linarith
    exact lt_card_of_lowerRegular hpε hα hSr hS'r (by norm_num) hn0 hm hlo

end MathlibExt.Combinatorics.QuasirandomOneFactorization

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Topology Finset MathlibExt.Combinatorics.QuasirandomOneFactorization

/-- **One-factorizations of regular lower-regular graphs.** For every real $p$ with
$0 < p < 1$ and every real $\alpha$ with $0 < \alpha \le p$, the following holds for every
sufficiently small real $\eta > 0$: for every real $\varepsilon$ with $0 < \varepsilon \le \eta$
there is an $N_0$ such that for every $N \ge N_0$ the following holds. Let $V$ be a finite set with
$|V| = N$ and $N$ even, and let $G$ be a graph on $V$, given as a finite set of two-element
subsets of $V$, that is lower $(p, \varepsilon)$-regular: for all disjoint $S, T \subseteq V$ with
$|S| \ge \varepsilon N$ and $|T| \ge \varepsilon N$, at least $(p - \varepsilon)|S||T|$ pairs
$(s, t) \in S \times T$ satisfy $\{s, t\} \in G$. If every vertex lies in exactly $d$ edges of
$G$, where $d$ is a natural number with $2 \le d$, $d + 2 \le N$ and $\alpha N \le d$, then $G$
is $d$-edge-colourable: there is a map $c$ from the edges of $G$ to $\{0, \dots, d-1\}$ with
$c(e) \ne c(f)$ for all distinct edges $e, f$ that share a vertex.

The proof takes $\eta < \alpha^4 / 100000$ and $N_0 = 100000/\alpha^4 + 128/\eta^4$.

Source: S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B 157
(2022), 429–450, Theorem 3.3, graph case.
-/
theorem shan_thm_3_3 : ShanThm33Statement := by
  intro p hp α hα
  have hα0 : 0 < α := hα.1
  have hαp : α ≤ p := hα.2
  have hα1 : α ≤ 1 := hαp.trans hp.2.le
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < α ^ 4 / 100000 :=
    (eventually_mem_nhdsWithin.mono fun x hx => Set.mem_Ioi.1 hx).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity)))
  filter_upwards [hsmall] with η hη
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (100000 / α ^ 4 + 128 / η ^ 4)] with N hN
  intro V _ _ hcard hEven G hG hlow d hdeg _ _ hαd
  subst hcard
  have hreg : ∀ v, (ofFinsetGraph G).degree v = d := fun v => by
    rw [degree_ofFinsetGraph hG]
    exact hdeg v
  obtain ⟨c, hc⟩ := exists_isProperSym2Coloring_of_lowerRegular (G := ofFinsetGraph G) hα0 hα1
    hαp hη.1 hη.2.le hε.2 hEven hN
    (fun S T hST hS hT => le_card_adj_of_isLowerRegGraphOn hlow hST hS hT) hreg hαd
  have hd : 0 < d := by
    have : (0 : ℝ) < d := lt_of_lt_of_le (by
      have : (0 : ℝ) < Fintype.card V := by
        have h1 : (0 : ℝ) < 100000 / α ^ 4 + 128 / η ^ 4 := by
          have := hη.1
          positivity
        linarith
      positivity) hαd
    exact_mod_cast this
  exact edgeColorable_of_isProperSym2Coloring hG hd hc

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
