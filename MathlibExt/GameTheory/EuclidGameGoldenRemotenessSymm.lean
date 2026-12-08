/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EuclidGameGoldenRemoteness

/-!
# Reciprocal golden-ratio bounds on optimal Euclid play

Swapping the two piles preserves the Calkin–Wilf row and the length of optimal play.
The bounds below 1 follow by applying the bounds above 1 to the reciprocal fraction.
-/

namespace MetaMathlibExt

open SpragueGrundy

private theorem calkinWilfRow_mem_swap {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ calkinWilfRow k) :
    p.swap ∈ calkinWilfRow k := by
  induction k generalizing p with
  | zero => simpa [calkinWilfRow, Prod.ext_iff, and_comm] using hp
  | succ k ih =>
    rw [calkinWilfRow, List.mem_flatMap] at hp ⊢
    obtain ⟨⟨a, b⟩, hab, hp⟩ := hp
    refine ⟨(b, a), ih hab, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl
    · right
      simp [Nat.add_comm]
    · left
      simp [Nat.add_comm]

private theorem euclidGame_mem_moves_swap {p q : ℕ × ℕ} (hq : q ∈ euclidGame.moves p) :
    q.swap ∈ euclidGame.moves p.swap := by
  obtain ⟨a, b⟩ := p
  apply (mem_euclidGame_moves.trans mem_euclidMoves_iff).mpr
  rcases (mem_euclidGame_moves.trans mem_euclidMoves_iff).mp hq with ⟨hb, j, hj, hlt, rfl⟩ | ⟨ha, j, hj, hlt, rfl⟩
  · exact Or.inr ⟨hb, j, hj, hlt, rfl⟩
  · exact Or.inl ⟨ha, j, hj, hlt, rfl⟩

private theorem euclid_smithRemoteness_swap (p : ℕ × ℕ) :
    smithRemoteness euclidGame p.swap = smithRemoteness euclidGame p := by
  induction p using (wfRel euclidGame).induction with
  | h p ih =>
    -- The recursive rule only depends on the set of remotenesses of legal followers.
    have hvalues : (euclidGame.moves p.swap).image (smithRemoteness euclidGame) =
        (euclidGame.moves p).image (smithRemoteness euclidGame) := by
      ext r
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨a, b⟩ := q
        obtain ⟨m, n⟩ := p
        have hq' : (b, a) ∈ euclidGame.moves (m, n) := euclidGame_mem_moves_swap hq
        exact ⟨(b, a), hq', (ih _ hq').symm⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.swap, euclidGame_mem_moves_swap hq, ih _ hq⟩
    rw [smithRemoteness_eq euclidGame p.swap, smithRemoteness_eq euclidGame p, hvalues]

/-- **Golden-ratio bounds for N-positions of maximal remoteness below 1.** Let $\varphi$ be the
golden ratio. If the pair $(m, n)$, read as the fraction $m/n$, lies in row $k$ of the Calkin–Wilf
tree, $m < n$, the position $(m, n)$ of Euclid is not a P-position, and its Smith remoteness in
Euclid equals $k$, then $1/(\varphi + 1) < m/n < 1/\varphi$.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Corollary 6.4. -/
public theorem golden_bounds_of_max_remoteness_N_symm (k m n : ℕ)
    (hk : (m, n) ∈ calkinWilfRow k) (hmn : m < n) (hN : euclidPPosition m n = false)
    (hr : SpragueGrundy.smithRemoteness euclidGame (show euclidGame.Pos from (m, n)) = k) :
    1 / (Real.goldenRatio + 1) < (m : ℝ) / n ∧ (m : ℝ) / n < 1 / Real.goldenRatio := by
  have hswap : smithRemoteness euclidGame (n, m) = smithRemoteness euclidGame (m, n) :=
    euclid_smithRemoteness_swap (m, n)
  have hN' : euclidPPosition n m = false := by
    apply Bool.eq_false_iff.mpr
    intro hP
    have he := (even_smithRemoteness_iff_isP euclidGame (n, m)).mpr
      ((euclidPPosition_eq_true_iff n m).mp hP)
    rw [hswap] at he
    have ht := (euclidPPosition_eq_true_iff m n).mpr
      ((even_smithRemoteness_iff_isP euclidGame (m, n)).mp he)
    exact Bool.false_ne_true (hN.symm.trans ht)
  obtain ⟨hlo, hhi⟩ := golden_bounds_of_max_remoteness_N k n m (calkinWilfRow_mem_swap hk) hmn
    hN' (hswap.trans hr)
  obtain ⟨hm, hn⟩ := calkinWilfRow_pos hk
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hφ := Real.goldenRatio_pos
  have hφ₁ := add_pos hφ (zero_lt_one' ℝ)
  refine ⟨(div_lt_div_iff₀ hφ₁ hn').2 ?_, (div_lt_div_iff₀ hn' hφ).2 ?_⟩
  · simpa only [one_mul, mul_comm (Real.goldenRatio + 1)] using (div_lt_iff₀ hm').1 hhi
  · simpa only [one_mul, mul_comm Real.goldenRatio] using (lt_div_iff₀ hm').1 hlo

end MetaMathlibExt
