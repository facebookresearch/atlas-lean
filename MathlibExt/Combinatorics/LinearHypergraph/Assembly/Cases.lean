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

They are combined into Theorem 1.1 at a fixed large $n$ by `edgeColorable_of_inst` in
`Assembly.lean`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The smallest scale.** Under `Consts.Good`, $\mu \le \beta\xi$ and $\mu \le \rho_1$. -/
private theorem Consts.μ_le (K : Consts) (hK : K.Good) : K.μ ≤ K.β * K.ξ ∧ K.μ ≤ K.ρ₁ := by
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
private theorem edgeColorable_of_final_coloring {H : Finset (Finset V)}
    (I : Finset (Fin (Fintype.card V))) (M : Fin (Fintype.card V) → Finset (Finset V))
    (hm : ∀ c ∈ I, IsMatchingFam id (M c))
    (h : EdgeColorable (H \ I.biUnion M) (univ \ I).card) :
    EdgeColorable H (Fintype.card V) := by
  obtain ⟨χ, hχ, hχI⟩ := exists_coloring_of_edgeColorable_card (univ \ I) h
  exact edgeColorable_of_colourMatchings H I M hm χ hχ fun e _ =>
    (Finset.mem_sdiff.1 (hχI e)).2

omit [DecidableEq V] in
/-- $|[n] \setminus I| = n - |I|$. -/
private theorem card_univ_sdiff_fin (I : Finset (Fin (Fintype.card V))) :
    (univ \ I).card = Fintype.card V - I.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Step 10 by Vizing's theorem.** If $H_{\mathrm{final}}$ is a graph with
$d_{H_{\mathrm{final}}}(w) + 1 + |I| \le n$ for all $w$, then $H$ is $n$-edge-colourable. -/
private theorem edgeColorable_of_final_degree_le {H : Finset (Finset V)}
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
private theorem typeA_huge {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ : ℕ} {β γ₁ σ ε : ℝ}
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
/-- **Theorem 1.1 in Type $A_1$** (Kang–Kelly–Kühn–Methuku–Osthus, the proof of Theorem 1.1 in Type
$A_1$, ending with Case 1 of Step 10). Let the constants of the hierarchy (2.1) satisfy **Arithmetic
conditions on the constants**, let $V$ be a finite set with $n = |V|$, and suppose that **The
results used, at $n$** holds for these constants. Let $H$ be a linear hypergraph on $V$ all of whose
edges have at least two vertices, and let $\varphi$ assign to every subset of $V$ a colour in $[n] =
\{0, \dots, n - 1\}$ such that $\varphi$ is a Type A colouring, with parameters $(r_1, r_0, \beta,
\gamma_1, \sigma)$, of the hypergraph $H_{\mathrm{med}} \cup H_{\mathrm{large}} = \{e \in H : |e| >
r_1\}$ ((6.1:a) of Theorem 6.1). If $H$ is not $(\rho_1, \varepsilon_1)$-full (Definition 2.2), then
$H$ admits a proper edge colouring with colours in $[n]$.

In the proof the reservoir is a pseudorandom reservoir (Proposition 10.3),
$S = U \setminus V^{(n-1)}(H)$, and $H_{\mathrm{final}}$ is coloured by Vizing's theorem.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 11, Step 10, Case 1)][kang2023efl]. -/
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

-- **Lower bound on the reservoir degree, regularising case.** For a regularising reservoir
-- $R_{\mathrm{res}} = R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ with $\rho\varepsilon + \xi \le
-- 20\varepsilon$, every vertex has $d_{R_{\mathrm{res}}}(v) \ge (\rho - 20\varepsilon) n$ and
-- $d_{R_{\mathrm{res}}}(v) \le (\rho + \xi) n$.
theorem IsRegularisingReservoir.degree_bounds {H 𝒱 Rabs Rreg : Finset (Finset V)} {ρ ξ ε : ℝ}
    (h : IsRegularisingReservoir H 𝒱 Rabs Rreg ρ ξ ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 ≤ ε)
    (hξ : ρ * ε + ξ ≤ 20 * ε) (v : V) :
    (ρ - 20 * ε) * Fintype.card V ≤ (degree (Rabs ∪ Rreg) v : ℝ) ∧
      (degree (Rabs ∪ Rreg) v : ℝ) ≤ (ρ + ξ) * Fintype.card V := by
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hdG : (degree (twoEdges id H) v : ℝ) ≤ Fintype.card V := by
    have := degree_le_card_sub_one (card_of_mem_twoEdges (E := id) (s := H)) v
    have : degree (twoEdges id H) v ≤ Fintype.card V := this.trans (Nat.sub_le _ _)
    exact_mod_cast this
  have hρdG := mul_le_mul_of_nonneg_left hdG hρ0
  have hρε : ρ * ε * Fintype.card V ≤ ε * Fintype.card V := by
    have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hε0 hρ1) hn0
    linarith
  by_cases hv : v ∈ nearFullVerts id H ε
  · have h1 := abs_le.1 (h.2.2.1 v hv)
    have h2 : (1 - ε) * Fintype.card V ≤ (degree (twoEdges id H) v : ℝ) := mem_highDeg.1 hv
    have h3 := mul_le_mul_of_nonneg_left h2 hρ0
    have hξn : (ρ * ε + ξ) * Fintype.card V ≤ 20 * ε * Fintype.card V :=
      mul_le_mul_of_nonneg_right hξ hn0
    constructor <;> nlinarith
  · obtain ⟨h1, h2⟩ := h.2.2.2 v hv
    have h3 := (le_max_right _ _).trans h1
    have hξn : 0 ≤ ρ * ε * Fintype.card V := by positivity
    exact ⟨h3, by linarith⟩

set_option maxHeartbeats 2000000 in
-- one application of Steps 3-9 with all its hypotheses, then Corollary 9.6
/-- **Theorem 1.1 in Type $A_2$** (Kang–Kelly–Kühn–Methuku–Osthus, the proof of Theorem 1.1 in Type
$A_2$, ending with Case 2 of Step 10). Let the constants of the hierarchy (2.1) satisfy **Arithmetic
conditions on the constants**, let $V$ be a finite set with $n = |V|$, and suppose that **The
results used, at $n$** holds for these constants. Let $H$ be a linear hypergraph on $V$ all of whose
edges have at least two vertices, and let $\varphi$ assign to every subset of $V$ a colour in $[n] =
\{0, \dots, n - 1\}$ such that $\varphi$ is a Type A colouring, with parameters $(r_1, r_0, \beta,
\gamma_1, \sigma)$, of the hypergraph $H_{\mathrm{med}} \cup H_{\mathrm{large}} = \{e \in H : |e| >
r_1\}$ ((6.1:a) of Theorem 6.1). If $H$ is $(\rho_1, \varepsilon_1)$-full (Definition 2.2), then $H$
admits a proper edge colouring with colours in $[n]$.

In the proof the reservoir is $R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ (Proposition 10.3 and
Lemma 10.4), $S = U$, and $H_{\mathrm{final}}$ is coloured by Vizing's theorem or by
Corollary 9.6.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 11, Step 10, Case 2)][kang2023efl]. -/
theorem edgeColorable_typeA2 (K : Consts) (hK : K.Good) (hI : K.Inst (Fintype.card V))
    (H : Finset (Finset V)) (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (φ : Finset V → Fin (Fintype.card V))
    (hA : IsTypeAColoring (largerEdges H K.r₁) K.r₁ K.r₀ K.β K.γ₁ K.σ φ)
    (hfull : IsFull H K.ρ₁ K.ε₁) : EdgeColorable H (Fintype.card V) := by
  classical
  obtain ⟨hμβξ, hμρ⟩ := K.μ_le hK
  obtain ⟨-, hgA2, -, hr₁3, hξ0, hβ0, hσ0, hσ1, h2ρσ, h20ε, h200, h28, h12, -, -, -, -, -, -, -,
    -, -, h4ξ⟩ := hK
  obtain ⟨-, -, hIA2, -, h106A, -, h104, h712, -, h103A2, -, h96, h22, hμ⟩ := hI
  have hgA2' := hgA2
  obtain ⟨hρa0, hρaρ, hρ1, hε0, hε1, hγ0, hgε, hgρ, hgξ, hξγ, hβγ, hr₁β, hr₀ρε⟩ := hgA2'
  simp only [Consts.typeA2] at hρa0 hρaρ hρ1 hε0 hε1 hγ0 hgε hgρ hgξ hξγ hβγ hr₁β hr₀ρε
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
  set G' := nearFullGraph id H K.ε₁ with hG'
  set 𝒱 := famV H HL φ K.ε₁ with h𝒱
  obtain ⟨hhugeU, hdiff, hdiff1⟩ := typeA_huge hH hr₁3 hε0.le hA
  obtain ⟨hprop, himg, -, Cmed, hCmc, hmed, hmedcov, hrest⟩ := hA
  have h𝒱c := card_famV_le_rpow H HL φ K.ε₁ hn8
  obtain ⟨Rrnd, hRsub, habsR, hlowR, -⟩ := h103A2 V rfl H hH 𝒱 h𝒱c
  set Rabs := Rrnd ∩ G' with hRabs
  obtain ⟨Rreg, hreg⟩ := h104 V rfl H hH hfull 𝒱 h𝒱c (univ_mem_famV _ _ _ _) Rabs habsR
  set Rres := Rabs ∪ Rreg with hRres
  have hRresG : Rres ⊆ twoEdges id H :=
    Finset.union_subset (Finset.inter_subset_left.trans hRsub) (hreg.2.1.trans Finset.sdiff_subset)
  obtain ⟨s', hs', hs'1, hs'2⟩ := h106A V rfl H hH 𝒱 (univ_mem_famV _ _ _ _) Rres hRresG
    (Or.inr (Or.inl ⟨Rabs, Rreg, rfl, habsR, hlowR, hreg⟩))
  have hRup : ∀ w ∉ U, (degree Rres w : ℝ) ≤
      K.ρ₁ * (1 - K.ε₁) * Fintype.card V + K.ξ * Fintype.card V := fun w hw =>
    (hreg.2.2.2 w hw).2
  have hS : (1 - 10 * K.ε₁) * Fintype.card V < U.card →
      (1 - K.ρ₁ + 5 * K.ε₁) * Fintype.card V ≤ (U.card : ℝ) := by
    intro h
    have : 15 * K.ε₁ * Fintype.card V ≤ K.ρ₁ * Fintype.card V :=
      mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith
  rcases exists_final K K.typeA2 hgA2 hr₁3 hξ0 hβ0 hIA2 h712 h22 hn H hH h2 φ hprop Cmed hCmc
    hmed hmedcov hrest hhugeU hdiff hdiff1 Rres Rabs hRresG Finset.subset_union_left habsR hRup
    s' hs' hs'1 hs'2 U subset_rfl hS with h | ⟨I, M, hm, -, hF3, hUC3, -, -, hUC3b, -, hT1, -,
      h1115⟩
  · exact h
  have hσn : 2 * K.ρ₁ * Fintype.card V ≤ K.σ * Fintype.card V :=
    mul_le_mul_of_nonneg_right h2ρσ hn0
  have hT1' := hT1 (by
    have : (1 - K.σ) * (Fintype.card V : ℝ) ≤ (1 - K.ρ₁) * (Fintype.card V - 1) - 1 := by
      nlinarith
    exact himg.trans this)
  set X := I.biUnion M with hX
  have hsubR : H \ X ⊆ Rres := by
    intro e he
    rcases hF3 e he with h | ⟨h1, h3⟩
    · exact h
    · have : e ∈ colorClass HL φ (φ e) := mem_colorClass.2 ⟨h1, rfl⟩
      rw [hT1' _ h3] at this
      exact absurd this (Finset.notMem_empty e)
  have hRresH : Rres ⊆ H := fun e he => by
    obtain ⟨i, hi, -, rfl⟩ := mem_twoEdges.1 (hRresG he)
    exact hi
  have hHf2 : ∀ e ∈ H \ X, e.card = 2 := fun e he => card_of_mem_twoEdges e (hRresG (hsubR he))
  by_cases hall : ∀ w, degree (H \ X) w + 1 + I.card ≤ Fintype.card V
  · exact edgeColorable_of_final_degree_le I M hm hHf2 hall w₀
  push Not at hall
  obtain ⟨w₁, hw₁⟩ := hall
  have hw₁' : degree (H \ X) w₁ = (univ \ I).card := by
    have := hUC3 w₁
    rw [card_univ_sdiff_fin]
    omega
  refine edgeColorable_of_final_coloring I M hm ?_
  -- Corollary 9.6
  have hsq0 : 0 < Real.sqrt K.γ₁ := Real.sqrt_pos.2 hγ0
  have hρε1 : K.ρ₁ * K.ε₁ ≤ 1 := by
    have := mul_le_mul hρ1 hε1 hε0.le (by norm_num)
    linarith
  have hξ1 : K.ξ < 1 := by linarith
  have hα1 : 14 * Real.sqrt K.γ₁ < 1 := by linarith
  have hlow : IsLowerRegGraphOn univ (H \ X) (K.ρ₁ / 4) (2 * Real.sqrt K.ε₁) := by
    refine isLowerRegGraphOn_final (Rabs := Rabs) (X := X) (α := 14 * Real.sqrt K.γ₁)
      (by linarith : (0:ℝ) < K.ρ₁)
      (by linarith) hε0 h200 hξ0 hξ1 (by positivity) hα1 h4ξ h12 hfull.1
      Finset.inter_subset_right hlowR (fun e he => ?_) fun v => ?_
    · obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
      exact Finset.mem_sdiff.2 ⟨hRresH (Finset.subset_union_left he1), he2⟩
    · refine le_trans ?_ (h1115 v)
      have : degree (Rabs \ (Rabs \ X)) v ≤ degree (Rres ∩ X) v := by
        refine degree_mono (fun e he => ?_) v
        rw [Finset.mem_sdiff, Finset.mem_sdiff] at he
        refine Finset.mem_inter.2 ⟨Finset.subset_union_left he.1, ?_⟩
        by_contra h
        exact he.2 ⟨he.1, h⟩
      exact_mod_cast this
  have hdeg_lo : ∀ v, (degree Rres v : ℝ) ≤ degree (H \ X) v + degree (Rres ∩ X) v := by
    intro v
    have h1 : Rres ⊆ (H \ X) ∪ (Rres ∩ X) := by
      intro e he
      by_cases heX : e ∈ X
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_inter.2 ⟨he, heX⟩))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.2 ⟨hRresH he, heX⟩))
    have := (degree_mono h1 v).trans (degree_union_le _ _ v)
    exact_mod_cast this
  have hρεε : K.ρ₁ * K.ε₁ ≤ K.ε₁ := mul_le_of_le_one_left hε0.le (by linarith)
  have hξε : K.ξ ≤ K.ε₁ := by linarith [Real.sqrt_nonneg K.γ₁]
  have hρεξ : K.ρ₁ * K.ε₁ + K.ξ ≤ 20 * K.ε₁ := by linarith
  have hbounds := fun v =>
    IsRegularisingReservoir.degree_bounds hreg (by linarith) (by linarith) hε0.le hρεξ v
  have hgn : 14 * Real.sqrt K.γ₁ * Fintype.card V ≤ K.ε₁ / 2 * Fintype.card V :=
    mul_le_mul_of_nonneg_right (by linarith) hn0
  have hξn : K.ξ * Fintype.card V ≤ K.ε₁ * Fintype.card V :=
    mul_le_mul_of_nonneg_right hξε hn0
  have hspread : ∀ v, ((univ \ I).card : ℝ) - degree (H \ X) v ≤ 22 * K.ε₁ * Fintype.card V := by
    intro v
    have hk : ((univ \ I).card : ℝ) ≤ degree Rres w₁ := by
      rw [← hw₁']; exact_mod_cast degree_mono hsubR w₁
    have h1 : (degree Rres w₁ : ℝ) ≤ (K.ρ₁ + K.ξ) * Fintype.card V := (hbounds w₁).2
    have h2 : (K.ρ₁ - 20 * K.ε₁) * Fintype.card V ≤ (degree Rres v : ℝ) := (hbounds v).1
    have h3 := hdeg_lo v
    have h4 : (degree (Rres ∩ X) v : ℝ) ≤ 14 * Real.sqrt K.γ₁ * Fintype.card V := h1115 v
    linarith
  have hcount : (univ \ I).card ≤
      (univ.filter fun v => degree (H \ X) v < (univ \ I).card).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun w => Fintype.card V ≤ degree (H \ X) w + I.card)
    rw [Finset.card_univ] at h1
    have h2 : (univ.filter fun w => ¬ Fintype.card V ≤ degree (H \ X) w + I.card) ⊆
        univ.filter fun v => degree (H \ X) v < (univ \ I).card := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw ⊢
      rw [card_univ_sdiff_fin]
      omega
    have h3 := Finset.card_le_card h2
    have h4 := hUC3b
    rw [card_univ_sdiff_fin] at h3 ⊢
    omega
  exact h96 V rfl (H \ X) hHf2 hlow (univ \ I).card (fun v => by
      have := hUC3 v; rw [card_univ_sdiff_fin]; omega) ⟨w₁, hw₁'⟩ hspread hcount

/-! ### Type B -/

set_option maxHeartbeats 2000000 in
-- one application of Steps 3-9 with all its hypotheses, then Lemma 9.2
/-- **Theorem 1.1 in Type $B$** (Kang–Kelly–Kühn–Methuku–Osthus, the proof of Theorem 1.1 in Type
$B$, ending with Case 3 of Step 10). Let the constants of the hierarchy (2.1) satisfy **Arithmetic
conditions on the constants**, let $V$ be a finite set with $n = |V|$, and suppose that **The
results used, at $n$** holds for these constants. Let $H$ be a linear hypergraph on $V$ all of whose
edges have at least two vertices, and let $\varphi$ assign to every subset of $V$ a colour in $[n] =
\{0, \dots, n - 1\}$ such that $\varphi$ is a Type B colouring, with parameters $(r_1, r_0, \beta,
\gamma_1, \delta, \gamma_2)$, of the hypergraph $H_{\mathrm{med}} \cup H_{\mathrm{large}} = \{e \in
H : |e| > r_1\}$ ((6.1:b) of Theorem 6.1). Then $H$ admits a proper edge colouring with colours in
$[n]$.

In the proof $|U| \le 2\delta n$ by (1.3) of Claim 1, no colour class is difficult, the
reservoir is $R_{\mathrm{abs}}$ (Proposition 10.3), $S = U$, and $H_{\mathrm{final}}$ is
coloured by keeping $\varphi$ on the medium and large edges and colouring the reservoir edges by
Lemma 9.2.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 11, Step 10, Case 3)][kang2023efl]. -/
theorem edgeColorable_typeB (K : Consts) (hK : K.Good) (hI : K.Inst (Fintype.card V))
    (H : Finset (Finset V)) (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (φ : Finset V → Fin (Fintype.card V))
    (hBc : IsTypeBColoring (largerEdges H K.r₁) K.r₁ K.r₀ K.β K.γ₁ K.δ K.γ₂ φ) :
    EdgeColorable H (Fintype.card V) := by
  classical
  obtain ⟨hμβξ, hμρ⟩ := K.μ_le hK
  obtain ⟨-, -, hgB, hr₁3, hξ0, hβ0, -, -, -, -, -, -, -, h3ρ, hδ0, h28δ, h8δ, hδε, hγδ, hβδ,
    hδr₀, hδγ₂, -⟩ := hK
  obtain ⟨-, -, -, hIB, -, h106B, -, h712, -, -, h103B, -, h22, hμ⟩ := hI
  have hgB' := hgB
  obtain ⟨hρa0, hρaρ, hρ1, hε0, hε1, hγ0, hgε, hgρ, hgξ, hξγ, hβγ, hr₁β, hr₀ρε⟩ := hgB'
  simp only [Consts.typeB] at hρa0 hρaρ hρ1 hε0 hε1 hγ0 hgε hgρ hgξ hξγ hβγ hr₁β hr₀ρε
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hμn : K.μ * Fintype.card V ≤ K.β * K.γ₂ * Fintype.card V := by
    have := mul_le_mul_of_nonneg_right hμβξ hn0
    have h' : K.β * K.ξ * Fintype.card V ≤ K.β * K.γ₂ * Fintype.card V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hβ0.le) hn0
    linarith
  have hn : (10 : ℝ) ^ 6 ≤ K.β * K.γ₂ * Fintype.card V := hμ.trans hμn
  have hρn : (10 : ℝ) ^ 6 ≤ K.ρ₁ * Fintype.card V :=
    hμ.trans (mul_le_mul_of_nonneg_right hμρ hn0)
  have hn6 : (10 : ℝ) ^ 6 ≤ Fintype.card V := by
    have hβγ1 : K.β * K.γ₂ ≤ 1 := by
      have hγ21 : K.γ₂ ≤ 1 := by
        have := Real.sq_sqrt hγ0.le
        nlinarith [Real.sqrt_nonneg K.γ₂]
      have := mul_le_mul (show K.β ≤ 1 by linarith) hγ21 hγ0.le zero_le_one
      linarith
    have := mul_le_mul_of_nonneg_right hβγ1 hn0
    linarith
  have hn8 : 8 ≤ Fintype.card V := by
    have : (8 : ℝ) ≤ Fintype.card V := by linarith
    exact_mod_cast this
  have hVne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  set HL := largerEdges H K.r₁ with hHL
  set U := nearFullVerts id H K.ε₂ with hU
  set G' := nearFullGraph id H K.ε₂ with hG'
  set 𝒱 := famV H HL φ K.ε₂ with h𝒱
  obtain ⟨hvol, hprop, hhugecov, Cmed, hCmc, hmed, hmedcov, hrest⟩ := hBc
  have hHLlin : IsLinear HL := hH.mono largerEdges_subset
  have hHLbig : ∀ e ∈ HL, K.r₁ < e.card := fun e he => (Finset.mem_filter.1 he).2
  -- Claim 1.3
  have hUδ : (U.card : ℝ) ≤ 2 * K.δ * Fintype.card V :=
    hH.card_nearFullVerts_le_of_vol (X := extremalEdges HL K.δ)
      (extremalEdges_subset.trans largerEdges_subset)
      (fun e he => hr₁3.trans (hHLbig e (extremalEdges_subset he)).le) hδ0.le (by linarith) hvol
      (by omega)
  have hUsmall : (U.card : ℝ) ≤ (1 - 10 * K.ε₂) * Fintype.card V := by
    have : 2 * K.δ * Fintype.card V ≤ (1 - 10 * K.ε₂) * Fintype.card V :=
      mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith
  have hδn : K.δ * Fintype.card V ≤ K.ε₂ * Fintype.card V := mul_le_mul_of_nonneg_right hδε hn0
  have hhugeU : ∀ e ∈ hugeEdges HL K.β,
      ((covered id (colorClass HL φ (φ e)) ∩ U).card : ℝ) ≤ K.ε₂ * Fintype.card V := by
    intro e he
    have h1 : (covered id (colorClass HL φ (φ e)) ∩ U).card ≤
        (covered id (colorClass HL φ (φ e))).card := Finset.card_le_card Finset.inter_subset_left
    have h1' : ((covered id (colorClass HL φ (φ e)) ∩ U).card : ℝ) ≤
        (covered id (colorClass HL φ (φ e))).card := by exact_mod_cast h1
    linarith [hhugecov e he]
  have hnodiff : ∀ e ∈ hugeEdges HL K.β,
      ¬ IsDifficult id H K.ε₂ (colorClass HL φ (φ e)) := fun e he =>
    not_isDifficult_of_card_covered_le hUδ h8δ (hhugecov e he)
  have hγ₁₂ : K.γ₁ * Fintype.card V ≤ K.γ₂ * Fintype.card V :=
    mul_le_mul_of_nonneg_right (by linarith) hn0
  obtain ⟨Rrnd, hRsub, habsR, -, -⟩ := h103B V rfl H hH 𝒱 (card_famV_le_rpow H HL φ K.ε₂ hn8)
  set Rres := Rrnd ∩ G' with hRres
  have hRresG : Rres ⊆ twoEdges id H := Finset.inter_subset_left.trans hRsub
  have hRres2 : ∀ e ∈ Rres, e.card = 2 := fun e he => card_of_mem_twoEdges e (hRresG he)
  obtain ⟨s', hs', hs'1, hs'2⟩ := h106B V rfl H hH 𝒱 (univ_mem_famV _ _ _ _) Rres hRresG
    (Or.inr (Or.inr ⟨habsR, h3ρ⟩))
  have hRup : ∀ w ∉ U, (degree Rres w : ℝ) ≤
      K.ρ₂ * (1 - K.ε₂) * Fintype.card V + K.ξ * Fintype.card V := by
    intro w hw
    have h1 := (abs_le.1 (habsR.2.1 univ (univ_mem_famV _ _ _ _) w).1).2
    rw [Finset.inter_univ, Finset.inter_univ] at h1
    have h2 : degree Rres w = (nbr Rres w).card := degree_eq_card_nbr hRres2 w
    have h3 : (nbr G' w).card ≤ degree (twoEdges id H) w := by
      rw [degree_eq_card_nbr card_of_mem_twoEdges]
      refine Finset.card_le_card fun u hu => ?_
      simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (Finset.mem_filter.1 hu).1
    have h4 : (degree (twoEdges id H) w : ℝ) < (1 - K.ε₂) * Fintype.card V :=
      not_le.1 fun h => hw (mem_highDeg.2 h)
    have h3' : ((nbr G' w).card : ℝ) ≤ degree (twoEdges id H) w := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left (h3'.trans h4.le) hρa0.le
    rw [h2]
    linarith
  rcases exists_final K K.typeB hgB hr₁3 hξ0 hβ0 hIB h712 h22 hn H hH h2 φ hprop Cmed hCmc
    hmed (fun c hc => (hmedcov c hc).trans hγ₁₂) hrest hhugeU
    (fun e he hd => absurd hd (hnodiff e he)) (fun e he _ _ hd _ => absurd hd (hnodiff e he))
    Rres Rres hRresG subset_rfl habsR hRup s' hs' hs'1 hs'2 U subset_rfl
    (fun h => absurd h (not_lt.2 hUsmall)) with h | ⟨I, M, hm, hcolM, hF3, -, -, hUC4, -, hT2, -,
      hF1, -⟩
  · exact h
  set X := I.biUnion M with hX
  have hdeg := hUC4 (Or.inr hUsmall)
  set Cf := univ \ I with hCf
  have hCfc : Cf.card = Fintype.card V - I.card := card_univ_sdiff_fin I
  have hIn : I.card + 1 ≤ Fintype.card V := by
    obtain ⟨w⟩ := hVne
    have := hdeg w
    omega
  set Gf := Rres \ X with hGf
  set HLf := HL.filter fun e => φ e ∈ Cf with hHLf
  have hRresH : Rres ⊆ H := fun e he => by
    obtain ⟨i, hi, -, rfl⟩ := mem_twoEdges.1 (hRresG he)
    exact hi
  have hGf2 : ∀ e ∈ Gf, e.card = 2 := fun e he => hRres2 e (Finset.mem_sdiff.1 he).1
  have hGfHf : Gf ⊆ H \ X := fun e he =>
    Finset.mem_sdiff.2 ⟨hRresH (Finset.mem_sdiff.1 he).1, (Finset.mem_sdiff.1 he).2⟩
  have hHLfHf : HLf ⊆ H \ X := by
    intro e he
    obtain ⟨heHL, heC⟩ := Finset.mem_filter.1 he
    refine Finset.mem_sdiff.2 ⟨largerEdges_subset heHL, fun heX => ?_⟩
    obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 heX
    rw [hcolM c hc e hec heHL] at heC
    exact (Finset.mem_sdiff.1 heC).2 hc
  have hdisj : Disjoint Gf HLf := by
    rw [Finset.disjoint_left]
    intro e he he'
    have := hGf2 e he
    have := hHLbig e (Finset.mem_filter.1 he').1
    omega
  have hHLflarge : HLf ⊆ largeEdges HL K.r₀ := by
    intro e he
    obtain ⟨heHL, heC⟩ := Finset.mem_filter.1 he
    exact (Finset.mem_sdiff.1 ((hT2 (φ e) (Finset.mem_sdiff.1 heC).2).1
      (mem_colorClass.2 ⟨heHL, rfl⟩))).1
  obtain ⟨Cw, hCw⟩ : ∃ Cw : V → Finset (Fin (Fintype.card V)),
      Cw = fun w => Cf.filter fun c => w ∈ covered id (colorClass HL φ c) := ⟨_, rfl⟩
  have hCwdeg : ∀ w, (Cw w).card ≤ degree HLf w := by
    intro w
    have hsub : Cw w ⊆ (HLf.filter fun e => w ∈ e).image φ := by
      intro c hc
      rw [hCw] at hc
      obtain ⟨hcC, hwc⟩ := Finset.mem_filter.1 hc
      obtain ⟨e, he, hwe⟩ := mem_covered.1 hwc
      obtain ⟨heHL, rfl⟩ := mem_colorClass.1 he
      exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heHL, hcC⟩, hwe⟩,
        rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsq0 : 0 ≤ Real.sqrt K.γ₂ := Real.sqrt_nonneg _
  have hC : 7 * (2 * K.δ) * Fintype.card V ≤ (Cf.card : ℝ) := by
    have h1 : (Cf.card : ℝ) = Fintype.card V - I.card := by
      rw [hCfc, Nat.cast_sub (by omega)]
    have h2 : 14 * K.δ * Fintype.card V + 12 * Real.sqrt K.γ₂ * Fintype.card V ≤
        K.ρ₂ * Fintype.card V := by
      have := mul_le_mul_of_nonneg_right (show 14 * K.δ + 12 * Real.sqrt K.γ₂ ≤ K.ρ₂ by linarith)
        hn0
      linarith
    have hF1' : (I.card : ℝ) ≤ (1 - K.ρ₂ + 12 * Real.sqrt K.γ₂) * Fintype.card V := hF1
    rw [h1]
    linarith
  have h1 : ∀ w, degree Gf w + (Cw w).card ≤ Cf.card := by
    intro w
    have hu : degree Gf w + degree HLf w ≤ degree (H \ X) w := by
      have := degree_union_of_disjoint hdisj w
      rw [← this]
      exact degree_mono (Finset.union_subset hGfHf hHLfHf) w
    have := hCwdeg w
    have := hdeg w
    omega
  have hnr₀ : (Fintype.card V : ℝ) / K.r₀ ≤ K.δ * Fintype.card V := by
    have hr₀ : (0 : ℝ) < K.r₀ := by nlinarith
    rw [div_le_iff₀ hr₀]
    have := mul_le_mul_of_nonneg_right hδr₀ hn0
    linarith
  have hr₀pos : 0 < K.r₀ := by
    have : (0 : ℝ) < K.r₀ := by nlinarith
    exact_mod_cast this
  have h3 : ∀ w, ((Cw w).card : ℝ) ≤ 2 * K.δ * Fintype.card V := by
    intro w
    have ha : (Cw w).card ≤ degree (largeEdges HL K.r₀) w :=
      (hCwdeg w).trans (degree_mono hHLflarge w)
    have hb := hHLlin.degree_largeEdges_le hr₀pos w
    have ha' : ((Cw w).card : ℝ) ≤ degree (largeEdges HL K.r₀) w := by exact_mod_cast ha
    have hδ1 : 0 ≤ K.δ * Fintype.card V := by positivity
    linarith
  have hβn : K.β * Fintype.card V ≤ K.δ * Fintype.card V := mul_le_mul_of_nonneg_right hβδ hn0
  have h4 : ∀ c, ((univ.filter fun w => c ∈ Cw w).card : ℝ) ≤ 2 * K.δ * Fintype.card V := by
    intro c
    have hδ1 : 0 ≤ K.δ * Fintype.card V := by positivity
    by_cases hc : c ∈ Cf
    · have hsub : (univ.filter fun w => c ∈ Cw w) ⊆ covered id (colorClass HL φ c) := by
        intro w hw
        rw [Finset.mem_filter, hCw] at hw
        exact (Finset.mem_filter.1 hw.2).2
      have := (hT2 c (Finset.mem_sdiff.1 hc).2).2
      have h' : ((univ.filter fun w => c ∈ Cw w).card : ℝ) ≤
          (covered id (colorClass HL φ c)).card := by exact_mod_cast Finset.card_le_card hsub
      linarith
    · have hemp : (univ.filter fun w => c ∈ Cw w) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun w _ hw => hc ?_
        rw [hCw] at hw
        exact (Finset.mem_filter.1 hw).1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      linarith
  have hcov : ∀ e ∈ Gf, (e ∩ U).Nonempty := fun e he =>
    (Finset.mem_filter.1 (Finset.inter_subset_right (Finset.mem_sdiff.1 he).1)).2
  obtain ⟨ψ, hψ, hψC⟩ := exists_isProperEdgeColoring_avoiding_lists (2 * K.δ) Gf hGf2 Cf hC Cw h1
    U hUδ hcov h3 h4
  -- the final colouring
  have hHLcol : ∀ e ∈ H \ X, e ∈ HL → φ e ∈ Cf := by
    intro e he heHL
    rcases hF3 e he with h | ⟨-, h⟩
    · have := hRres2 e h
      have := hHLbig e heHL
      omega
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩
  have hGfmem : ∀ e ∈ H \ X, e ∉ HL → e ∈ Gf := by
    intro e he heHL
    rcases hF3 e he with h | ⟨h, -⟩
    · exact Finset.mem_sdiff.2 ⟨h, (Finset.mem_sdiff.1 he).2⟩
    · exact absurd h heHL
  refine edgeColorable_of_colourMatchings H I M hm (fun e => if e ∈ HL then φ e else ψ e)
    ?_ ?_
  · intro e he f hf hef hint hχ
    obtain ⟨w, hw⟩ := hint
    rw [Finset.mem_inter] at hw
    by_cases heL : e ∈ HL <;> by_cases hfL : f ∈ HL <;> simp only [heL, hfL, ↓reduceIte] at hχ
    · exact hprop e heL f hfL hef ⟨w, Finset.mem_inter.2 hw⟩ hχ
    · have hfG := hGfmem f hf hfL
      refine (hψC f hfG).2 w hw.2 ?_
      rw [← hχ, hCw]
      exact Finset.mem_filter.2 ⟨hHLcol e he heL,
        mem_covered.2 ⟨e, mem_colorClass.2 ⟨heL, rfl⟩, hw.1⟩⟩
    · have heG := hGfmem e he heL
      refine (hψC e heG).2 w hw.1 ?_
      rw [hχ, hCw]
      exact Finset.mem_filter.2 ⟨hHLcol f hf hfL,
        mem_covered.2 ⟨f, mem_colorClass.2 ⟨hfL, rfl⟩, hw.2⟩⟩
    · exact hψ e (hGfmem e he heL) f (hGfmem f hf hfL) hef ⟨w, Finset.mem_inter.2 hw⟩ hχ
  · intro e he
    by_cases heL : e ∈ HL
    · simp only [heL, ↓reduceIte]
      exact (Finset.mem_sdiff.1 (hHLcol e he heL)).2
    · simp only [heL, ↓reduceIte]
      exact (Finset.mem_sdiff.1 (hψC e (hGfmem e he heL)).1).2

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
