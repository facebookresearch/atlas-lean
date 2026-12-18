/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
public import MathlibExt.Combinatorics.LinearHypergraph.UniformEmbedding

/-!
# Section 4 statements from the proved embedding lemma

This file derives `Lemma44Statement` and `Lemma44ExactStatement`, the two forms of Lemma 4.4 of
D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), from the construction in
`LinearHypergraph.UniformEmbedding`, and restates (2.2).

## Main results

* `eq_2_2 : Eq22Statement`.
* `lemma_4_4 : Lemma44Statement`.
* `lemma_4_4_exact : Lemma44ExactStatement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Kang–Kelly–Kühn–Methuku–Osthus, inequality (2.2).** For every real $\alpha \in (0, 1)$ there
is $n_0$ such that for every $n \ge n_0$: if $H$ is a linear hypergraph on a finite vertex set $V$
with $|V| = n$ (any two distinct edges share at most one vertex), then at most $2/\alpha$ edges $e
\in H$ satisfy $|e| \ge \alpha n$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (equation (2.2))][kang2023efl]. -/
theorem eq_2_2 : Eq22Statement := eq22

/-- **Embedding into an exactly regular uniform hypergraph** (Kang–Kelly–Kühn–Methuku–Osthus,
Lemma 4.4, exact-degree variant). Let $r \ge 2$ and $D \ge 1$ be integers, let $V$ be a finite set
with $N = |V|$, and let $H = (E_i)_{i \in s}$ be a linear multi-hypergraph on $V$ (a family of
subsets of $V$ indexed by a finite set $s$ with $|E_i \cap E_j| \le 1$ for distinct $i, j \in s$)
such that $1 \le |E_i| \le r$ for every $i \in s$ and every vertex lies in at most $D$ of the edges
$E_i$. Then there are a finite set $W$, an injection $\phi : V \to W$, an $r$-uniform linear
hypergraph $H_{\mathrm{unif}}$ on $W$ in which every vertex has degree exactly $D$, and a map $i
\mapsto \mathrm{tr}(i)$, injective on $s$, with $\mathrm{tr}(i) \in H_{\mathrm{unif}}$ and
$\mathrm{tr}(i) \cap \phi(V) = \phi(E_i)$ for every $i \in s$, such that every edge of
$H_{\mathrm{unif}}$ that is not $\mathrm{tr}(i)$ for any $i \in s$ contains at most one vertex of
$\phi(V)$, and $|W| \le 4 r^2 D^2 (N + r N D)$. No largeness of $N$ or $D$ is assumed.

This is not the paper's statement: the degrees in $H_{\mathrm{unif}}$ are exactly $D$ rather
than in $[D - C, D]$, there is no clause on the vertices with $d_H(v) \ge D - C$, and the bound
on $|W|$ differs. The paper applies Lemma 4.4 only in the proof of Lemma 8.1.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 4.4)][kang2023efl]. -/
theorem lemma_4_4_exact : Lemma44ExactStatement := by
  intro r hr D hD V _ _ ι _ E s hlin hcard hΔ
  obtain ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdeg, hinj, htr, hrest, hcardW⟩ :=
    UniformEmbedding.lemma44Statement_holds r hr D hD E s hlin hcard hΔ
  refine ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdeg, hinj,
    fun i hi => ⟨(htr i hi).1, fun v => ?_⟩, hrest, ?_⟩
  · rw [← (htr i hi).2]
    simp [UErestrict]
  · exact_mod_cast hcardW

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 4.4** (embedding into an almost regular
uniform hypergraph). Let $r \ge 3$ be an integer. There are $N_0 \in \mathbb N$
and reals $C_0, D_0$ for which the following holds for every integer $N \ge N_0$ and all reals
$C \ge C_0$ and $D \ge D_0$. Let $V$ be a finite set with $|V| = N$ and let $H = (E_i)_{i \in s}$
be a linear multi-hypergraph on $V$: a family of subsets of $V$ indexed by a finite set $s$ with
$|E_i \cap E_j| \le 1$ for all distinct $i, j \in s$. Assume $1 \le |E_i| \le r$ for every
$i \in s$ and $d_H(v) \le D$ for every $v \in V$, where $d_H(v)$ is the number of $i \in s$ with
$v \in E_i$. Then there are a finite set $W$, an injection $\phi : V \to W$, an $r$-uniform
linear hypergraph $H_{\mathrm{unif}}$ on $W$ and a map $i \mapsto \mathrm{tr}(i)$, injective on
$s$, with $\mathrm{tr}(i) \in H_{\mathrm{unif}}$ and $\mathrm{tr}(i) \cap \phi(V) = \phi(E_i)$
for every $i \in s$, such that:

- (4.4.1) every edge of $H_{\mathrm{unif}}$ that is not $\mathrm{tr}(i)$ for any $i \in s$
  contains at most one vertex of $\phi(V)$;
- (4.4.2) $D - C \le d_{H_{\mathrm{unif}}}(w) \le D$ for every $w \in W$, and
  $d_{H_{\mathrm{unif}}}(\phi(v)) = d_H(v)$ for every $v \in V$ with $d_H(v) \ge D - C$;
- (4.4.3) $|W| \le r (r - 1)^2 D^3 N$.

The paper allows arbitrary edges, with the hierarchy $0 < 1/N_0, 1/D_0, 1/C_0 \ll 1/r \le 1/3$,
and asks in (4.4.1) for $H \subseteq H_{\mathrm{unif}}|_{V(H)}$ with every edge of
$H_{\mathrm{unif}}|_{V(H)} \setminus H$ a single vertex; here the edges of $H$ are nonempty.

The proof shows that $C \ge 1$ and $D \ge 4r$ suffice, for every $N$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 4.4)][kang2023efl]. -/
theorem lemma_4_4 : Lemma44Statement := by
  intro r hr
  have hev : ∀ᶠ p : ℕ × ℝ × ℝ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.1 ∧ (4 * r : ℝ) ≤ p.2.2 :=
    Eventually.prod_inr ((eventually_ge_atTop 1).prod_mk (eventually_ge_atTop _)) _
  filter_upwards [hev] with p hp V _ _ hV ι _ E s hlin hcard hΔ
  classical
  obtain ⟨hC, hD⟩ := hp
  have hD0 : 0 ≤ p.2.2 := by
    have : (0 : ℝ) ≤ 4 * r := by positivity
    linarith
  have hD'le : (⌊p.2.2⌋₊ : ℝ) ≤ p.2.2 := Nat.floor_le hD0
  have hD'gt : p.2.2 - 1 < ⌊p.2.2⌋₊ := Nat.sub_one_lt_floor p.2.2
  have hrD' : 4 * r ≤ ⌊p.2.2⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hΔ' : ∀ v, mdegree E s v ≤ ⌊p.2.2⌋₊ := fun v => Nat.le_floor (hΔ v)
  obtain ⟨τ, hτdef⟩ : ∃ τ : V → ℕ, ∀ v, τ v =
      if p.2.2 - p.2.1 ≤ (mdegree E s v : ℝ) then mdegree E s v else ⌊p.2.2⌋₊ :=
    ⟨_, fun _ => rfl⟩
  have hτ : ∀ v, mdegree E s v ≤ τ v := by
    intro v
    rw [hτdef]
    split_ifs
    · exact le_rfl
    · exact hΔ' v
  have hτD : ∀ v, τ v ≤ ⌊p.2.2⌋₊ := by
    intro v
    rw [hτdef]
    split_ifs
    · exact hΔ' v
    · exact le_rfl
  have hτC : ∀ v, p.2.2 - p.2.1 ≤ (τ v : ℝ) ∧ (τ v : ℝ) ≤ p.2.2 := by
    intro v
    rw [hτdef]
    split_ifs with h
    · exact ⟨h, hΔ v⟩
    · exact ⟨by linarith, hD'le⟩
  obtain ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdegV, hdeg, hinj, htr, hrest, hcardW⟩ :=
    UniformEmbedding.exists_uniform_embedding_of_target r (by omega) ⌊p.2.2⌋₊ (by omega) E s hlin
      (fun i hi => ⟨card_pos.2 (hcard i hi).1, (hcard i hi).2⟩) τ hτ hτD
  refine ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hinj,
    fun i hi => ⟨(htr i hi).1, fun v => ?_⟩, hrest, fun w => ?_, fun v hv => ?_, ?_⟩
  · rw [← (htr i hi).2]
    simp [UErestrict]
  · rcases hdeg w with h | ⟨v, h⟩
    · rw [h]
      exact ⟨by linarith, hD'le⟩
    · rw [h]
      exact hτC v
  · rw [hdegV v, hτdef]
    simp [hv]
  · have hs := UniformEmbedding.card_le_card_mul_of_mdegree_le E s
      (fun i hi => card_pos.2 (hcard i hi).1) hΔ'
    have hmax : max r ⌊p.2.2⌋₊ = ⌊p.2.2⌋₊ := max_eq_right (by omega)
    rw [hmax] at hcardW
    have hN : Fintype.card W ≤ r * (r - 1) ^ 2 * ⌊p.2.2⌋₊ ^ 3 * Fintype.card V := by
      generalize ⌊p.2.2⌋₊ = D at hcardW hs hrD'
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      rw [show m + 2 - 1 = m + 1 by omega]
      set N := Fintype.card V
      have hkey : 2 * D * (1 + (m + 2) * D) ≤ (m + 1) ^ 2 * D ^ 3 := by
        have h1 : D ^ 3 ≤ (m + 1) ^ 2 * D ^ 3 :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have h2 : 4 * (m + 2) * D ^ 2 ≤ D ^ 3 := by
          calc 4 * (m + 2) * D ^ 2 ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hrD'
            _ = D ^ 3 := by ring
        have h3 : D ≤ (m + 2) * D ^ 2 := by nlinarith
        nlinarith
      calc Fintype.card W ≤ (N + (m + 2) * #s) * ((m + 2) * (2 * D)) := hcardW
        _ ≤ (N + (m + 2) * (N * D)) * ((m + 2) * (2 * D)) := by gcongr
        _ = (m + 2) * N * (2 * D * (1 + (m + 2) * D)) := by ring
        _ ≤ (m + 2) * N * ((m + 1) ^ 2 * D ^ 3) := by gcongr
        _ = (m + 2) * (m + 1) ^ 2 * D ^ 3 * N := by ring
    have hcast : (Fintype.card W : ℝ) ≤
        ((r * (r - 1) ^ 2 * ⌊p.2.2⌋₊ ^ 3 * Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast hN
    rw [hV] at hcast
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at hcast
    refine hcast.trans ?_
    gcongr

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
