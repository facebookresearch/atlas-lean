/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Finish
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Claim
import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Graph
import MathlibExt.Combinatorics.SimpleGraph.ForbiddenListEdgeColoring

/-!
# The three cases of the proof of the Erdős–Faber–Lovász theorem

Steps 1, 2 and 10 of the proof of Theorem 1.1 in Section 11 of D. Y. Kang, T. Kelly,
D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math.
198 (2023), 537–618 (arXiv:2101.04698), for each of the three types $A_1$, $A_2$, $B$ of
Definition 11.1: the reservoir of Step 2 (Proposition 10.3, and Lemma 10.4 for $A_2$), the
regularised sub-multi-hypergraph (Lemma 10.6), Steps 3–9 (`exists_final`), and the colouring
of $H_{\mathrm{final}}$ in Step 10 (Vizing's theorem for $A_1$; Vizing's theorem or
Corollary 9.6 for $A_2$; Lemma 9.2 for $B$).

## Main results

* `edgeColorable_typeA1`, `edgeColorable_typeA2`, `edgeColorable_typeB`.
* `edgeColorable_of_inst`: Theorem 1.1 at a fixed large $n$, from `Consts.Inst`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The smallest scale.** Under `Consts.Good`, $\mu \le \beta\xi$ and $\mu \le \rho_1$. -/
theorem Consts.μ_le (K : Consts) (hK : K.Good) : K.μ ≤ K.β * K.ξ ∧ K.μ ≤ K.ρ₁ := by
  obtain ⟨⟨hρ0, -, hρ1, hε0, hε1, hγ0, hgε, -, -, hξγ, hβγ, -⟩, -,
    ⟨hρ20, -, hρ21, hε20, hε21, hγ20, hgε2, -⟩, -, hξ0, hβ0, -, -, -, -, -, -, -, -, hδ0, h28δ,
    h8δ, -⟩ := hK
  simp only [Consts.typeA1, Consts.typeB] at *
  have hγ1 : K.γ₁ ≤ 1 := by
    have := Real.sq_sqrt hγ0.le
    nlinarith [Real.sqrt_nonneg K.γ₁]
  have hg1 := Real.sqrt_nonneg K.γ₁
  have hg2 := Real.sqrt_nonneg K.γ₂
  have hδ1 : K.δ ≤ 1 := by linarith
  set P := K.δ * Real.sqrt K.γ₁ * Real.sqrt K.γ₂ * K.ε₁ * K.ε₂ * K.ρ₂ with hP
  have hP0 : 0 ≤ P := by positivity
  have hP1 : P ≤ 1 := by
    have h1 : K.δ * Real.sqrt K.γ₁ ≤ 1 := by nlinarith
    have h2 : K.δ * Real.sqrt K.γ₁ * Real.sqrt K.γ₂ ≤ 1 := by nlinarith
    have h3 : K.δ * Real.sqrt K.γ₁ * Real.sqrt K.γ₂ * K.ε₁ ≤ 1 := by nlinarith
    have h4 : K.δ * Real.sqrt K.γ₁ * Real.sqrt K.γ₂ * K.ε₁ * K.ε₂ ≤ 1 := by nlinarith
    rw [hP]
    nlinarith
  have hμ : K.μ = K.β * K.ξ * K.ρ₁ * P := by unfold Consts.μ; rw [hP]; ring
  have hβξ0 : 0 ≤ K.β * K.ξ := by positivity
  have hβξ : K.β * K.ξ ≤ 1 := by nlinarith
  constructor
  · rw [hμ]
    have : K.ρ₁ * P ≤ 1 := by nlinarith
    calc K.β * K.ξ * K.ρ₁ * P = K.β * K.ξ * (K.ρ₁ * P) := by ring
      _ ≤ K.β * K.ξ * 1 := mul_le_mul_of_nonneg_left this hβξ0
      _ = K.β * K.ξ := mul_one _
  · rw [hμ]
    have : K.β * K.ξ * P ≤ 1 := by nlinarith
    calc K.β * K.ξ * K.ρ₁ * P = K.ρ₁ * (K.β * K.ξ * P) := by ring
      _ ≤ K.ρ₁ * 1 := mul_le_mul_of_nonneg_left this hρ0.le
      _ = K.ρ₁ := mul_one _

/-! ### Step 10: colouring the rest with the colours outside $I$ -/

/-- **Finishing from a colouring of $H_{\mathrm{final}}$.** If the matchings $M_c$, $c \in I$,
are given and $H_{\mathrm{final}} = H \setminus \bigcup_{c \in I} M_c$ is
$|[n] \setminus I|$-edge-colourable, then $H$ is $n$-edge-colourable. -/
theorem edgeColorable_of_final_coloring {H : Finset (Finset V)}
    (I : Finset (Fin (Fintype.card V))) (M : Fin (Fintype.card V) → Finset (Finset V))
    (hm : ∀ c ∈ I, IsMatchingFam id (M c))
    (h : EdgeColorable (H \ I.biUnion M) (univ \ I).card) :
    EdgeColorable H (Fintype.card V) := by
  obtain ⟨χ, hχ, hχI⟩ := exists_coloring_of_edgeColorable_card (univ \ I) h
  exact edgeColorable_of_matchings H I M hm χ hχ fun e _ => (Finset.mem_sdiff.1 (hχI e)).2

omit [DecidableEq V] in
/-- $|[n] \setminus I| = n - |I|$. -/
theorem card_univ_sdiff_fin (I : Finset (Fin (Fintype.card V))) :
    (univ \ I).card = Fintype.card V - I.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Step 10 by Vizing's theorem.** If $H_{\mathrm{final}}$ is a graph with
$d_{H_{\mathrm{final}}}(w) + 1 + |I| \le n$ for all $w$, then $H$ is $n$-edge-colourable. -/
theorem edgeColorable_of_final_degree_le {H : Finset (Finset V)}
    (I : Finset (Fin (Fintype.card V))) (M : Fin (Fintype.card V) → Finset (Finset V))
    (hm : ∀ c ∈ I, IsMatchingFam id (M c)) (h2 : ∀ e ∈ H \ I.biUnion M, e.card = 2)
    (hdeg : ∀ w, degree (H \ I.biUnion M) w + 1 + I.card ≤ Fintype.card V) (w₀ : V) :
    EdgeColorable H (Fintype.card V) := by
  refine edgeColorable_of_final_coloring I M hm ?_
  have hk := hdeg w₀
  have := edgeColorable_of_degree_le (H \ I.biUnion M) h2 ((univ \ I).card - 1) fun w => by
    have := hdeg w
    rw [card_univ_sdiff_fin]
    omega
  rwa [Nat.sub_add_cancel (by rw [card_univ_sdiff_fin]; omega)] at this

/-! ### Type A -/

/-- **Huge colours in Type A.** In a Type A colouring of the medium and large edges of a
linear hypergraph $H$ ($r_1 \ge 3$), the class of a huge edge $e$ is $\{e\}$, it meets $U$ in at
most $\varepsilon n$ vertices, and two huge edges with difficult classes have the same colour
((1.1) and (1.4)). -/
theorem typeA_huge {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ : ℕ} {β γ₁ σ ε : ℝ}
    (hr₁ : 3 ≤ r₁) (hε : 0 ≤ ε) {φ : Finset V → Fin (Fintype.card V)}
    (hA : IsTypeAColoring (largerEdges H r₁) r₁ r₀ β γ₁ σ φ) :
    (∀ e ∈ hugeEdges (largerEdges H r₁) β,
      ((covered id (colorClass (largerEdges H r₁) φ (φ e)) ∩ nearFullVerts id H ε).card : ℝ) ≤
        ε * Fintype.card V) ∧
    (∀ e ∈ hugeEdges (largerEdges H r₁) β,
      IsDifficult id H ε (colorClass (largerEdges H r₁) φ (φ e)) →
        colorClass (largerEdges H r₁) φ (φ e) = {e}) ∧
    (∀ e ∈ hugeEdges (largerEdges H r₁) β, ∀ f ∈ hugeEdges (largerEdges H r₁) β,
      IsDifficult id H ε (colorClass (largerEdges H r₁) φ (φ e)) →
      IsDifficult id H ε (colorClass (largerEdges H r₁) φ (φ f)) → φ e = φ f) := by
  have hcls := fun e (he : e ∈ hugeEdges (largerEdges H r₁) β) =>
    IsTypeAColoring.colorClass_eq_singleton hA he
  have hmemH : ∀ e ∈ hugeEdges (largerEdges H r₁) β, e ∈ H := fun e he =>
    largerEdges_subset (hugeEdges_subset he)
  refine ⟨fun e he => ?_, fun e he _ => hcls e he, fun e he f hf hde hdf => ?_⟩
  · rw [hcls e he, covered_id_singleton]
    rcases (e ∩ nearFullVerts id H ε).eq_empty_or_nonempty with h | ⟨w, hw⟩
    · rw [h, Finset.card_empty, Nat.cast_zero]
      positivity
    · rw [Finset.mem_inter] at hw
      have h3 : 3 ≤ e.card := hr₁.trans (Finset.mem_filter.1 (hugeEdges_subset he)).2.le
      have := hH.card_le_of_mem_nearFullVerts (hmemH e he) h3 hw.1 hw.2
      exact (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
        ((e ∩ nearFullVerts id H ε).card : ℝ) ≤ e.card).trans this
  · by_contra hne
    have hef : e ≠ f := fun h => hne (h ▸ rfl)
    rw [hcls e he] at hde
    rw [hcls f hf] at hdf
    exact hH.not_isDifficult_pair (hmemH e he) (hmemH f hf) hef hde hdf

set_option maxHeartbeats 1000000 in
-- one application of Steps 3-9 with all its hypotheses
/-- **Theorem 1.1 in Type $A_1$.** If $\varphi$ is a Type A colouring of the medium and large
edges and $H$ is not $(\rho_1, \varepsilon_1)$-full, then $H$ is $n$-edge-colourable: the
reservoir is a pseudorandom reservoir (Proposition 10.3), $S = U \setminus V^{(n-1)}(H)$, and
$H_{\mathrm{final}}$ is coloured by Vizing's theorem. -/
theorem edgeColorable_typeA1 (K : Consts) (hK : K.Good) (hI : K.Inst (Fintype.card V))
    (H : Finset (Finset V)) (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (φ : Finset V → Fin (Fintype.card V))
    (hA : IsTypeAColoring (largerEdges H K.r₁) K.r₁ K.r₀ K.β K.γ₁ K.σ φ)
    (hfull : ¬ IsFull H K.ρ₁ K.ε₁) : EdgeColorable H (Fintype.card V) := by
  classical
  obtain ⟨hμβξ, hμρ⟩ := K.μ_le hK
  obtain ⟨hgA1, -, -, hr₁3, hξ0, hβ0, hσ0, hσ1, h2ρσ, -⟩ := hK
  obtain ⟨-, hIA1, -, -, h106A, -, -, h712, h103A1, -, -, -, h22, hμ⟩ := hI
  have hgA1' := hgA1
  obtain ⟨hρa0, hρaρ, hρ1, hε0, hε1, hγ0, hgε, hgρ, hgξ, hξγ, hβγ, hr₁β, hr₀ρε⟩ := hgA1'
  simp only [Consts.typeA1] at hρa0 hρaρ hρ1 hε0 hε1 hγ0 hgε hgρ hgξ hξγ hβγ hr₁β hr₀ρε
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hμn : K.μ * Fintype.card V ≤ K.β * K.γ₁ * Fintype.card V := by
    have := mul_le_mul_of_nonneg_right hμβξ hn0
    have h' : K.β * K.ξ * Fintype.card V ≤ K.β * K.γ₁ * Fintype.card V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hβ0.le) hn0
    linarith
  have hn : (10 : ℝ) ^ 6 ≤ K.β * K.γ₁ * Fintype.card V := hμ.trans hμn
  have hρn : (10 : ℝ) ^ 6 ≤ K.ρ₁ * Fintype.card V :=
    hμ.trans (mul_le_mul_of_nonneg_right hμρ hn0)
  have hn6 : (10 : ℝ) ^ 6 ≤ Fintype.card V := by
    have := mul_le_mul_of_nonneg_right (show K.ρ₁ ≤ 1 by linarith) hn0
    linarith
  have hn8 : 8 ≤ Fintype.card V := by
    have : (8 : ℝ) ≤ Fintype.card V := by linarith
    exact_mod_cast this
  have hV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w₀⟩ := hV
  set HL := largerEdges H K.r₁ with hHL
  set U := nearFullVerts id H K.ε₁ with hU
  set 𝒱 := famV H HL φ K.ε₁ with h𝒱
  obtain ⟨hhugeU, hdiff, hdiff1⟩ := typeA_huge hH hr₁3 hε0.le hA
  obtain ⟨hprop, himg, -, Cmed, hCmc, hmed, hmedcov, hrest⟩ := hA
  obtain ⟨Rrnd, hRsub, habsR, -, hpsR⟩ := h103A1 V rfl H hH 𝒱 (card_famV_le_rpow H HL φ K.ε₁ hn8)
  obtain ⟨s', hs', hs'1, hs'2⟩ := h106A V rfl H hH 𝒱 (univ_mem_famV _ _ _ _) Rrnd hRsub
    (Or.inl hpsR)
  have hRup : ∀ w ∉ U, (degree Rrnd w : ℝ) ≤
      K.ρ₁ * (1 - K.ε₁) * Fintype.card V + K.ξ * Fintype.card V := by
    intro w hw
    have h1 := (abs_le.1 (hpsR.2.1 w)).2
    have h2 : (degree (twoEdges id H) w : ℝ) < (1 - K.ε₁) * Fintype.card V :=
      not_le.1 fun h => hw (mem_highDeg.2 h)
    have h3 := mul_le_mul_of_nonneg_left h2.le (by linarith : (0 : ℝ) ≤ K.ρ₁)
    linarith
  have hS : (1 - 10 * K.ε₁) * Fintype.card V < U.card →
      (1 - K.ρ₁ + 5 * K.ε₁) * Fintype.card V ≤ ((U \ degEq H (Fintype.card V - 1)).card : ℝ) :=
    hH.le_card_sdiff_degEq_of_not_isFull h2 hfull
  rcases exists_final K K.typeA1 hgA1 hr₁3 hξ0 hβ0 hIA1 h712 h22 hn H hH h2 φ hprop Cmed hCmc
    hmed hmedcov hrest hhugeU hdiff hdiff1 Rrnd (Rrnd ∩ nearFullGraph id H K.ε₁) hRsub
    Finset.inter_subset_left habsR hRup s' hs' hs'1 hs'2 (U \ degEq H (Fintype.card V - 1))
    Finset.sdiff_subset hS with h | ⟨I, M, hm, -, hF3, -, -, hUC4, -, -, hT1, -, -⟩
  · exact h
  -- T1: no medium or large edge is left
  have hσn : 2 * K.ρ₁ * Fintype.card V ≤ K.σ * Fintype.card V :=
    mul_le_mul_of_nonneg_right h2ρσ hn0
  have hT1' := hT1 (by
    have : (1 - K.σ) * (Fintype.card V : ℝ) ≤ (1 - K.ρ₁) * (Fintype.card V - 1) - 1 := by
      nlinarith
    exact himg.trans this)
  have hsubR : H \ I.biUnion M ⊆ Rrnd := by
    intro e he
    rcases hF3 e he with h | ⟨h1, h3⟩
    · exact h
    · have : e ∈ colorClass HL φ (φ e) := mem_colorClass.2 ⟨h1, rfl⟩
      rw [hT1' _ h3] at this
      exact absurd this (Finset.notMem_empty e)
  refine edgeColorable_of_final_degree_le I M hm
    (fun e he => card_of_mem_twoEdges e (hRsub (hsubR he)))
    (hUC4 (Or.inl Finset.sdiff_disjoint)) w₀

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
