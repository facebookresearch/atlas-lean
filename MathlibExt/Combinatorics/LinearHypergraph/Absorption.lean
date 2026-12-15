/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Absorption.Basic
public import MathlibExt.Combinatorics.LinearHypergraph.Absorption.Pseudorandom
public import MathlibExt.Combinatorics.LinearHypergraph.Absorption.Typicality

/-!
# Vertex absorption

Section 7 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698): absorbers
are robust (Observation 7.3), and edge-disjoint matchings that are absorbable extend, through
edges of the absorber, to matchings with perfect or nearly-perfect coverage of the set $U$ of
vertices of nearly full degree (Lemmas 7.6, 7.7 and 7.11, in
`MathlibExt.Combinatorics.LinearHypergraph.Absorption.Pseudorandom` and
`MathlibExt.Combinatorics.LinearHypergraph.Absorption.Typicality`).

## Main results

* `isAbsorber_of_subset_of_degree_sdiff_le`: deleting edges of small maximum degree from an
  absorber gives an absorber.
* `obs_7_3`: Observation 7.3, the statement `Obs73Statement`.
* `lemma_7_6`, `lemma_7_7`, `lemma_7_11`: Lemmas 7.6, 7.7 and 7.11.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

/-- **Deleting a sparse part of an absorber** (Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.3). Let
$V$ be a finite vertex set with $n = |V|$, let $H = (E_i)_{i \in s}$ be a multi-hypergraph on $V$
(an indexed family of vertex sets over a finite index set $s$), let $\mathcal V$ be a family of
subsets of $V$, and let $\rho, \gamma, \xi, \varepsilon, \alpha$ be real numbers. Let $R$ be a
$(\rho, \gamma, \xi, \varepsilon)$-absorber for $\mathcal V$, and let $R' \subseteq R$ be such that
every vertex $v$ lies in at most $\alpha n$ edges of $R \setminus R'$, that is,
$d_{R \setminus R'}(v) \le \alpha n$. Then $R'$ is a $(\rho, \gamma + \alpha, \xi,
\varepsilon)$-absorber for $\mathcal V$.

Here $G = H^{(2)}$ is the graph of the edges $E_i$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$, $G'$ is the set of edges of $G$ that meet $U$, and $R$
is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for $\mathcal V$ (Definition 7.2) when
$R \subseteq G'$, $R$ is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and $R$ is upper
$(\rho, \xi, G')$-regular (Definition 7.1).

This is the second part of Observation 7.3 without the paper's assumptions
$\rho, \gamma, \xi, \varepsilon \in (0, 1)$ and that $H$ is linear; no condition on the constants or
on linearity is needed (derived here). -/
theorem isAbsorber_of_subset_of_degree_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} {E : ι → Finset V} {s : Finset ι} {𝒱 R R' : Finset (Finset V)}
    {ρ γ ξ ε α : ℝ} (hR : IsAbsorber E s 𝒱 R ρ γ ξ ε) (hR'R : R' ⊆ R)
    (hdeg : ∀ v, (degree (R \ R') v : ℝ) ≤ α * Fintype.card V) :
    IsAbsorber E s 𝒱 R' ρ (γ + α) ξ ε := by
  have hR2 : ∀ e ∈ R, e.card = 2 := hR.card_eq_two
  obtain ⟨hsub, htyp, hreg⟩ := hR
  have hfilt : ∀ v Y, nbr R' v ∩ Y =
      (nbr R v ∩ Y).filter fun w => ({w, v} : Finset V) ∉ R \ R' := by
    intro v Y
    ext w
    simp only [mem_filter, mem_inter, mem_nbr, Finset.mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hR'R h1, h2⟩, fun _ => h1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3 h1, h2⟩
  have key : ∀ v Y, ((nbr R v ∩ Y).card : ℝ) - α * Fintype.card V ≤ (nbr R' v ∩ Y).card ∧
      ((nbr R' v ∩ Y).card : ℝ) ≤ (nbr R v ∩ Y).card := by
    intro v Y
    refine ⟨?_, ?_⟩
    · rw [hfilt]
      have := card_nbr_inter_sub_degree_le hR2 (R \ R') v Y
      linarith [hdeg v]
    · have : nbr R' v ∩ Y ⊆ nbr R v ∩ Y := by
        intro x hx
        rw [mem_inter, mem_nbr] at hx ⊢
        exact ⟨hR'R hx.1, hx.2⟩
      exact_mod_cast card_le_card this
  have hsd : ∀ (T : Finset (Finset V)) v (X : Finset V), nbr T v \ X = nbr T v ∩ (univ \ X) := by
    intro T v X
    ext x
    simp
  refine ⟨hR'R.trans hsub, fun X hX v => ?_, fun S T hST hS hT => ?_⟩
  · obtain ⟨h1, h2⟩ := htyp X hX v
    have hα : 0 ≤ α * Fintype.card V := le_trans (Nat.cast_nonneg _) (hdeg v)
    obtain ⟨k1, k2⟩ := key v X
    obtain ⟨k3, k4⟩ := key v (univ \ X)
    rw [← hsd] at k3 k4
    rw [← hsd] at k3 k4
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine le_trans ?_ (hreg S T hST hS hT)
    have : nearFullGraph E s ε ∩ R' ⊆ nearFullGraph E s ε ∩ R := fun x hx =>
      mem_inter.2 ⟨(mem_inter.1 hx).1, hR'R (mem_inter.1 hx).2⟩
    exact_mod_cast eBetween_mono_graph this S T


/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.3.** Robustness of absorbers. Let
$\rho, \gamma, \xi, \varepsilon \in (0, 1)$, let $V$ be a finite vertex set with $n = |V|$, let
$H = (E_i)_{i \in s}$ be a linear multi-hypergraph on $V$ (an indexed family of vertex sets over a
finite index set $s$ with $|E_i \cap E_j| \le 1$ for distinct $i, j \in s$), let $\mathcal V$ be a
family of subsets of $V$, and let $R$ be a $(\rho, \gamma, \xi, \varepsilon)$-absorber for
$\mathcal V$. Then:

* $R$ is a $(\rho, \gamma', \xi, \varepsilon)$-absorber for $\mathcal V$ for every real $\gamma'$
  with $\gamma < \gamma' < 1$;
* for every real $\alpha$ and every $R' \subseteq R$ with $d_{R \setminus R'}(v) \le \alpha n$ for
  every vertex $v$ (that is, $\Delta(R \setminus R') \le \alpha n$), the set $R'$ is a $(\rho,
  \gamma + \alpha, \xi, \varepsilon)$-absorber for $\mathcal V$.

Here $G = H^{(2)}$ is the graph of the edges $E_i$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$, $G'$ is the set of edges of $G$ that meet $U$, and a
$(\rho, \gamma, \xi, \varepsilon)$-absorber for $\mathcal V$ (Definition 7.2) is a set
$R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and upper
$(\rho, \xi, G')$-regular (Definition 7.1). The proof uses neither the range conditions nor
linearity.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Observation 7.3. -/
theorem obs_7_3 : Obs73Statement := by
  intro ρ _ γ _ ξ _ ε _ V _ _ ι E s 𝒱 R _ hR
  exact ⟨fun γ' hγ' _ => hR.mono_gamma hγ'.le, fun α R' hR'R hdeg =>
    isAbsorber_of_subset_of_degree_sdiff_le hR hR'R hdeg⟩

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
