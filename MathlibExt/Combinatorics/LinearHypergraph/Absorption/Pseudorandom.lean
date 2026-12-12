/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Absorption.Basic
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Absorption

/-!
# Absorption for pseudorandom matchings

Lemma 7.6 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698): edge-disjoint
matchings $N_1, \dots, N_k$ that are absorbable by pseudorandomness extend, through edges of the
absorber $R$, to matchings with perfect coverage of $U$ when $|U| \le n/100$.

Each $N_i$ is extended by a matching of $R$ between $U \setminus V(N_i)$ and
$V \setminus (U \cup V(N_i))$, avoiding the edges already used (Observation 7.8 through
`exists_matching_covering_of_isAbsorber`).

## Main results

* `lemma_7_6_of_le`: Lemma 7.6 with explicit constants.
* `lemma_7_6`: Lemma 7.6, the statement `Lemma76Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Topology

/-- **Lemma 7.6 with explicit constants.** Let $0 < \rho \le 1$, $\varepsilon \le 1/100$,
$0 < \gamma \le \rho/1000$, $0 \le \kappa \le \gamma\rho/1000$, $0 \le \xi \le \kappa$ and
$n \ge 1$. Let $(E, s)$ be a linear multi-hypergraph on $n$ vertices, $R \subseteq H^{(2)}$,
$k \le \kappa n$, and $N_1, \dots, N_k$ edge-disjoint matchings such that each
$(H, N_i, R, \emptyset)$ is $(\rho, \varepsilon, \gamma, \kappa, \xi)$-absorbable by
pseudorandomness. If $|U| \le n/100$, there are edge-disjoint matchings $N_i' \supseteq N_i$ with
$N_i' \setminus N_i \subseteq R$ having perfect coverage of $U$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 7.6. -/
theorem lemma_7_6_of_le {ρ ε γ κ ξ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε1 : ε ≤ 1 / 100)
    (hγ : 0 < γ) (hγρ : γ ≤ ρ / 1000) (hκ : 0 ≤ κ) (hκγ : κ ≤ γ * ρ / 1000) (hξ : 0 ≤ ξ)
    (hξκ : ξ ≤ κ) {V : Type*} [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    {ι : Type*} [DecidableEq ι] (E : ι → Finset V) (s : Finset ι) (hlin : IsLinearFam E s)
    (R : Finset (Finset V)) (hR : R ⊆ twoEdges E s) (k : ℕ)
    (hk : (k : ℝ) ≤ κ * Fintype.card V) (N : Fin k → Finset ι) (hN : IsMatchingSystem E s N)
    (habs : ∀ i, AbsorbableByPseudorandomness E s (N i) R ∅ ρ ε γ κ ξ)
    (hU : ((nearFullVerts E s ε).card : ℝ) ≤ Fintype.card V / 100) :
    ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
      (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
      PerfectCoverage E N' (nearFullVerts E s ε) := by
  classical
  have hnr : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ Fintype.card V := by linarith
  have hNR : ∀ i, ∀ j ∈ N i, E j ∉ R := fun i => by
    obtain ⟨𝒱, hb, -⟩ := habs i
    exact hb.2.2.2.2.2.2.2
  obtain ⟨N', hN', hsub, hcov⟩ := exists_extension_of_step hlin hR hN hNR
    (nearFullVerts E s ε) (fun _ => ∅) (by
    intro i F hF
    obtain ⟨𝒱, hb, hpr⟩ := habs i
    have habsR : IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε := hb.2.2.2.2.2.2.1
    have hU𝒱 : nearFullVerts E s ε ∈ 𝒱 := hb.2.2.2.2.1
    have hξρ : ξ ≤ ρ := by
      have : γ * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      linarith
    have hγρn : 0 < γ * ρ * Fintype.card V := mul_pos (mul_pos hγ hρ) (by linarith)
    have hκn : κ * Fintype.card V ≤ γ * ρ / 1000 * Fintype.card V :=
      mul_le_mul_of_nonneg_right hκγ hn0
    have hD : ∀ a ∈ nearFullVerts E s ε \ covered E (N i), γ * ρ * Fintype.card V / 2 ≤
        ((nbr R a ∩ ((univ \ nearFullVerts E s ε) \ covered E (N i))).filter
          fun b => ({b, a} : Finset V) ∉ F).card := by
      intro a ha
      have haU : a ∈ nearFullVerts E s ε := (mem_sdiff.1 ha).1
      have e1 := card_nbr_inter_sub_degree_le habsR.card_eq_two F a
        ((univ \ nearFullVerts E s ε) \ covered E (N i))
      have e2 : (degree F a : ℝ) ≤ κ * Fintype.card V := le_trans (by exact_mod_cast hF a) hk
      have hBeq : nbr R a ∩ ((univ \ nearFullVerts E s ε) \ covered E (N i)) =
          (nbr R a \ nearFullVerts E s ε) \ covered E (N i) := by
        ext x
        simp only [mem_inter, mem_sdiff, mem_univ, true_and]
        tauto
      have e3 := (hpr.bounds (nbr_sdiff_mem_family ∅ haU)).1
      have e4 := habsR.le_card_nbr_sdiff hU𝒱 haU
      have e5 := sub_le_card_sdiff (le_card_nbr_twoEdges haU) (nearFullVerts E s ε)
      rw [hBeq] at e1 ⊢
      have f0 : ε * Fintype.card V ≤ 1 / 100 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hε1 hn0
      have f1 : (98 / 100 : ℝ) * Fintype.card V ≤
          (nbr (twoEdges E s) a \ nearFullVerts E s ε).card := by linarith
      have f2 := mul_le_mul_of_nonneg_left f1 hρ.le
      have f3 : 10 * γ * Fintype.card V ≤ ρ / 100 * Fintype.card V :=
        mul_le_mul_of_nonneg_right (by linarith) hn0
      have f4 : (97 / 100 : ℝ) * ρ * Fintype.card V ≤ (nbr R a \ nearFullVerts E s ε).card := by
        linarith
      have f5 := mul_le_mul_of_nonneg_left f4 hγ.le
      linarith
    have hA := (hpr.bounds (mem_insert_self _ _)).2
    obtain ⟨M, hMR, hMF, hMm, hAcov, hMsub⟩ := exists_matching_covering_of_isAbsorber habsR
      hρ.le hξ F (A := nearFullVerts E s ε \ covered E (N i))
      (B := (univ \ nearFullVerts E s ε) \ covered E (N i)) sdiff_subset
      (disjoint_left.2 fun x hx hxU => (mem_sdiff.1 (mem_sdiff.1 hx).1).2 hxU) hD (by
        have : ξ * Fintype.card V ≤ γ * ρ / 1000 * Fintype.card V :=
          mul_le_mul_of_nonneg_right (by linarith) hn0
        linarith) (by
        have g1 : (ρ + ξ) * ((nearFullVerts E s ε \ covered E (N i)).card : ℝ) ≤
            (2 * ρ) * (nearFullVerts E s ε \ covered E (N i)).card :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have g2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * ρ by linarith)
        have g3 : ρ * (γ * (nearFullVerts E s ε).card) ≤ ρ * (γ * (Fintype.card V / 100)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hγ.le) hρ.le
        have g4 : ρ * (κ * Fintype.card V) ≤ 1 * (κ * Fintype.card V) :=
          mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hκ hn0)
        linarith)
    refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
    · refine disjoint_left.2 fun x hx hxW => ?_
      rcases mem_union.1 (hMsub hx) with h | h
      · exact (mem_sdiff.1 h).2 hxW
      · exact (mem_sdiff.1 h).2 hxW
    · intro x hx
      rw [mem_sdiff, mem_union, not_or] at hx
      exact absurd (hAcov (mem_sdiff.2 ⟨hx.1, hx.2.1⟩)) hx.2.2)
  exact ⟨N', hN', hsub, perfectCoverage_of_sdiff_eq_empty hcov⟩

/-- **Lemma 7.6 (absorption when $U$ is small).** For constants
$0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$ and $n \ge n_0$: let
$H$ be a linear multi-hypergraph on $n$ vertices, $R \subseteq E(G)$, $k \le \kappa n$, and
$N_1, \dots, N_k$ edge-disjoint matchings such that each $(H, N_i, R, \emptyset)$ is
absorbable by pseudorandomness. If $|U| \le n/100$, there are edge-disjoint matchings
$N_i' \supseteq N_i$ with $N_i' \setminus N_i \subseteq R$ having perfect coverage of $U$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 7.6. -/
theorem lemma_7_6 : Lemma76Statement := by
  have h1 : ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ρε ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (1 / 100) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT (by norm_num))
  filter_upwards [h1] with ρε hρε
  rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo] at hρε
  obtain ⟨⟨hρ0, hρ1⟩, -, hε1⟩ := hρε
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρε.1 / 1000 by positivity)] with γ hγ
  have hγ0 : 0 < γ := hγ.1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < γ * ρε.1 / 1000 by positivity)] with κ hκ
  filter_upwards [Ioo_mem_nhdsGT hκ.1] with ξ hξ
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  intro V _ _ hV ι _ E s hlin R hR k hk N hN habs hU
  subst hV
  exact lemma_7_6_of_le hρ0 hρ1.le hε1.le hγ0 hγ.2.le hκ.1.le hκ.2.le hξ.1.le hξ.2.le hn E s
    hlin R hR k hk N hN habs hU

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
