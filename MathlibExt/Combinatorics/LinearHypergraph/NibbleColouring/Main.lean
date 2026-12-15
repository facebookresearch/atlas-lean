/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Nibble
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Partition
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Leftover
import Mathlib.Analysis.Complex.ExponentialBounds
public import MathlibExt.Combinatorics.LinearHypergraph.Absorption
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The main colouring lemma

This file proves Lemma 8.2 (the main colouring lemma) of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), from Lemmas 8.1, 7.6 and 7.7.

The $D$ colours are split into $K = \lceil 2/\kappa \rceil$ blocks by residue modulo $K$, and
the edges of $H'$ are distributed over the blocks with degrees proportional to the block sizes
(`exists_degree_partition`). The blocks are then processed one at a time: Lemma 8.1 colours
most edges of the current part of $H'$ by pseudorandom matchings, and Lemma 7.6 or 7.7 extends
these matchings with edges of the unused part of the absorber $R$ so that they cover $U$.
`ColouringInv` records what holds after the first $j$ blocks.

## Main definitions

* `ColouringInv`: the state after processing the blocks below $j$.

## Main results

* `lemma_8_2_of_lemma_8_1`, `lemma_8_2`: Lemma 8.2.
-/

@[expose] public section

open Filter Finset Topology

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

-- State of the main colouring lemma after $j$ blocks. For a linear multi-hypergraph $(E, s)$, the
-- sub-hypergraph $s'$, the absorber $R$, the sets $U$ and $S$, the matchings $M$, the assignment
-- `part` of edges of $s'$ to blocks and the assignment `blk` of colours to blocks, $N$ satisfies:
-- (1) $N$ is a family of edge-disjoint matchings of $(E, s)$ with $N_c \supseteq M_c$; (2) every
-- edge of $N_c \setminus M_c$ is an edge of $s'$ in a block below $j$ or an edge of $R$; (3) $N_c =
-- M_c$ for colours in blocks $\ge j$; (4) every vertex lies in at most $\gamma P_j$ edges of $R$
-- used by $N$ and in at most $\gamma P_j / 2$ unused edges of $s'$ in blocks below $j$, where $P_j$
-- is the number of colours in blocks below $j$; (5) the matchings of the colours in blocks below
-- $j$ have perfect coverage of $U$ if $|U| \le (1 - 2\varepsilon) n$, and nearly-perfect coverage
-- with defects in $S$ otherwise.
def ColouringInv {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {D K : ℕ}
    (E : ι → Finset V)
    (s s' : Finset ι) (R : Finset (Finset V)) (U S : Finset V) (M : Fin D → Finset ι)
    (part : ι → Fin K) (blk : Fin D → Fin K) (γ ε : ℝ) (j : ℕ) (N : Fin D → Finset ι) :
    Prop :=
  IsMatchingSystem E s N ∧ (∀ c, M c ⊆ N c) ∧
    (∀ c, ∀ y ∈ N c \ M c, (y ∈ s' ∧ (part y).val < j) ∨ E y ∈ R) ∧
    (∀ c, j ≤ (blk c).val → N c = M c) ∧
    (∀ w, (((univ.biUnion N).filter fun y => E y ∈ R ∧ w ∈ E y).card : ℝ) ≤
      γ * ((univ.filter fun c => (blk c).val < j).card : ℝ)) ∧
    (∀ w, (((s'.filter fun y => w ∈ E y ∧ (part y).val < j) \ univ.biUnion N).card : ℝ) ≤
      γ * ((univ.filter fun c => (blk c).val < j).card : ℝ) / 2) ∧
    ((U.card : ℝ) ≤ (1 - 2 * ε) * Fintype.card V →
      ∀ c, (blk c).val < j → U ⊆ covered E (N c)) ∧
    ((1 - 2 * ε) * Fintype.card V < U.card →
      (∀ u ∈ U, (univ.filter fun c => (blk c).val < j ∧ u ∉ covered E (N c)).card ≤ 1) ∧
      ∀ c, (blk c).val < j → (U \ covered E (N c)).card ≤ 1 ∧ U \ covered E (N c) ⊆ S)

section Inv

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {D K : ℕ} {E : ι → Finset V}
  {s s' : Finset ι} {R : Finset (Finset V)} {U S : Finset V} {M : Fin D → Finset ι}
  {part : ι → Fin K} {blk : Fin D → Fin K} {γ ε : ℝ}

/-- **Initial state.** Before any block is processed, $N = M$ is a valid state. -/
private theorem colouringInv_zero (hM : IsMatchingSystem E (s \ s') M)
    (hMR : ∀ i, ∀ j ∈ M i, E j ∉ R) :
    ColouringInv E s s' R U S M part blk γ ε 0 M := by
  refine ⟨⟨fun c => ⟨(hM.1 c).1.trans sdiff_subset, (hM.1 c).2⟩, hM.2⟩, fun c => subset_rfl,
    fun c y hy => absurd (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2,
    fun c _ => rfl, fun w => ?_, fun w => ?_, fun _ c hc => absurd hc (Nat.not_lt_zero _),
    fun _ => ⟨fun u _ => ?_, fun c hc => absurd hc (Nat.not_lt_zero _)⟩⟩
  · have h0 : ((univ.biUnion M).filter fun y => E y ∈ R ∧ w ∈ E y) = ∅ := by
      refine filter_false_of_mem fun y hy h => ?_
      obtain ⟨c, -, hc⟩ := mem_biUnion.1 hy
      exact hMR c y hc h.1
    simp [h0]
  · simp
  · simp

end Inv

/-- **One block of the main colouring lemma.** Given a state after the blocks below $j < K$,
Lemma 8.1 (for $n$-vertex hypergraphs, with constants $\kappa$, $\gamma/4$, $r$, $\sqrt\beta$) and
Lemmas 7.6 and 7.7 (with constants $\rho$, $\varepsilon$, $\gamma/4$, $\kappa$, $\xi$) give a state
after the blocks below $j + 1$, provided the numerical conditions listed hold. -/
private theorem colouring_step {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {n D K r : ℕ} {ρ ε γ κ ξ β : ℝ} (hV : Fintype.card V = n)
    (h81n : ∀ D : ℕ, (n : ℝ) ^ (1 / 2 : ℝ) ≤ D → D ≤ n →
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s s' : Finset ι), IsLinearFam E s →
        s' ⊆ s → (∀ i ∈ s', (E i).card ≤ r) →
        (∀ w, |(mdegree E s' w : ℝ) - D| ≤ Real.sqrt β * D) →
      ∀ (FV : Finset (Finset V)) (FE : Finset (Finset ι)), (∀ F ∈ FE, F ⊆ s') →
        (FV.card : ℝ) ≤ (n : ℝ) ^ Real.log n → (FE.card : ℝ) ≤ (n : ℝ) ^ Real.log n →
      ∀ M : Fin D → Finset ι, IsMatchingSystem E (s \ s') M →
        (∀ i, ((covered E (M i)).card : ℝ) ≤ Real.sqrt β * D) →
        (∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
          Real.sqrt β * D) →
      ∃ N : Fin D → Finset ι, IsMatchingSystem E s N ∧
        (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ s') ∧ (∀ i, IsPseudorandom E (N i) FV (γ / 4) κ) ∧
        ∀ F ∈ FE, ((F \ univ.biUnion N).card : ℝ) ≤
          γ / 4 * F.card + κ * max (F.card : ℝ) D)
    (h76n : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
      ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
      ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
        (∀ i, AbsorbableByPseudorandomness E s (N i) R ∅ ρ ε (γ / 4) κ ξ) →
        ((nearFullVerts E s ε).card : ℝ) ≤ n / 100 →
      ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
        (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
        PerfectCoverage E N' (nearFullVerts E s ε))
    (h77n : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
      ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
      ∀ S : Finset V, S ⊆ nearFullVerts E s ε →
        ((1 - 2 * ε) * n < (nearFullVerts E s ε).card → γ / 4 * n ≤ (S.card : ℝ)) →
      ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
        (∀ i, AbsorbableByPseudorandomness E s (N i) R S ρ ε (γ / 4) κ ξ) →
        (n : ℝ) / 100 ≤ (nearFullVerts E s ε).card →
      ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
        (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
        (((nearFullVerts E s ε).card : ℝ) ≤ (1 - 2 * ε) * n →
          PerfectCoverage E N' (nearFullVerts E s ε)) ∧
        ((1 - 2 * ε) * n < (nearFullVerts E s ε).card →
          NearlyPerfectCoverage E N' (nearFullVerts E s ε) S))
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hκγ : κ ≤ γ / 16) (hβγ : Real.sqrt β ≤ γ / 2)
    (hβ4 : Real.sqrt β ≤ 1 / 4) (hDn : D ≤ n)
    (hFVn : 2 * (n : ℝ) + 3 ≤ (n : ℝ) ^ Real.log n)
    (E : ι → Finset V) (s s' : Finset ι) (hlin : IsLinearFam E s) (hs' : s' ⊆ s)
    (𝒱 R : Finset (Finset V)) (hRG : R ⊆ twoEdges E s) (hU𝒱 : nearFullVerts E s ε ∈ 𝒱)
    (huniv : univ ∈ 𝒱) (hRabs : IsAbsorber E s 𝒱 R ρ γ ξ ε)
    (hs'R : ∀ i ∈ s', E i ∉ R ∧ (E i).card ≤ r)
    (S : Finset V) (hSU : S ⊆ nearFullVerts E s ε)
    (hSc : (1 - 2 * ε) * n < (nearFullVerts E s ε).card → D + γ * n ≤ (S.card : ℝ))
    (M : Fin D → Finset ι) (hM : IsMatchingSystem E (s \ s') M)
    (hMR : ∀ i, ∀ j ∈ M i, E j ∉ R) (hMc : ∀ i, ((covered E (M i)).card : ℝ) ≤ β * D)
    (hMe : ∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
      β * D)
    (part : ι → Fin K) (blk : Fin D → Fin K)
    (hpart : ∀ w k, |((s'.filter fun y => w ∈ E y ∧ part y = k).card : ℝ) -
      (univ.filter fun c => blk c = k).card| ≤
        Real.sqrt β * (univ.filter fun c => blk c = k).card)
    (hnk : ∀ k, (n : ℝ) ^ (1 / 2 : ℝ) ≤ (univ.filter fun c => blk c = k).card ∧
      ((univ.filter fun c => blk c = k).card : ℝ) ≤ κ * n ∧
      β * D ≤ Real.sqrt β * (univ.filter fun c => blk c = k).card)
    {j : ℕ} (hj : j < K) {N : Fin D → Finset ι}
    (hN : ColouringInv E s s' R (nearFullVerts E s ε) S M part blk γ ε j N) :
    ∃ N' : Fin D → Finset ι,
      ColouringInv E s s' R (nearFullVerts E s ε) S M part blk γ ε (j + 1) N' := by
  classical
  obtain ⟨hNsys, hMN, hNnew, hNun, hNR, hNs', hNperf, hNnear⟩ := hN
  set U := nearFullVerts E s ε with hUdef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsβ0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  set k : Fin K := ⟨j, hj⟩ with hk
  have hblkk : ∀ c, blk c = k ↔ (blk c).val = j := fun c => by rw [hk, Fin.ext_iff]
  set Ik := univ.filter fun c : Fin D => blk c = k with hIk
  set nk := Ik.card with hnkdef
  obtain ⟨hnk1, hnkκ, hnkβ⟩ := hnk k
  have hnkD : nk ≤ D := (card_le_univ _).trans (by simp)
  have hnkn : nk ≤ n := hnkD.trans hDn
  set eI := Ik.equivFin with heI
  set idx : Fin nk → Fin D := fun i => (eI.symm i).1 with hidx
  have hidx_inj : Function.Injective idx := fun a b h => eI.symm.injective (Subtype.ext h)
  have hidx_blk : ∀ i, blk (idx i) = k := fun i => (mem_filter.1 (eI.symm i).2).2
  have hidx_eI : ∀ c (hc : c ∈ Ik), idx (eI ⟨c, hc⟩) = c := fun c hc => by simp [hidx]
  have heI_idx : ∀ i, eI ⟨idx i, (eI.symm i).2⟩ = i := fun i => by simp [hidx]
  set P := (univ.filter fun c : Fin D => (blk c).val < j).card with hP
  have hPD : P ≤ D := (card_le_univ _).trans (by simp)
  have hPnext : (univ.filter fun c : Fin D => (blk c).val < j + 1).card = P + nk := by
    rw [hP, hnkdef, ← card_union_of_disjoint]
    · congr 1
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_union, hIk, hblkk]
      omega
    · rw [disjoint_left]
      intro c h1 h2
      have := (hblkk c).1 (mem_filter.1 h2).2
      have := (mem_filter.1 h1).2
      omega
  -- the sets used in this block
  set Rj := R \ (univ.biUnion N).image E with hRj
  set Bj := (univ.filter fun c : Fin D => (blk c).val < j).biUnion
    (fun c => U \ covered E (N c)) with hBj
  set Sj := S \ Bj with hSj
  set sk := s'.filter fun y => part y = k with hsk
  set FV : Finset (Finset V) := insert ∅ (insert U (insert Sj (absorptionFamily Rj U))) with hFV
  set FE : Finset (Finset ι) := (univ : Finset V).image fun w => sk.filter fun y => w ∈ E y
    with hFE
  set M' : Fin nk → Finset ι := fun i => M (idx i) with hM'
  have hsks' : sk ⊆ s' := filter_subset _ _
  have hdegk : ∀ w, (mdegree E sk w : ℝ) = (s'.filter fun y => w ∈ E y ∧ part y = k).card := by
    intro w
    unfold mdegree
    congr 2
    ext y
    simp only [hsk, mem_filter]
    tauto
  have hdegk' : ∀ w, |(mdegree E sk w : ℝ) - nk| ≤ Real.sqrt β * nk := fun w => by
    rw [hdegk]
    exact hpart w k
  -- Lemma 8.1 on this block
  have hFEsub : ∀ F ∈ FE, F ⊆ sk := by
    intro F hF
    obtain ⟨w, -, rfl⟩ := mem_image.1 hF
    exact filter_subset _ _
  have hFVcard : (FV.card : ℝ) ≤ (n : ℝ) ^ Real.log n := by
    have h1 : (absorptionFamily Rj U).card ≤ 2 * n := by
      unfold absorptionFamily
      have hU : U.card ≤ n := hV ▸ card_le_univ U
      calc _ ≤ (U.image fun u => nbr Rj u ∩ U).card + (U.image fun u => nbr Rj u \ U).card :=
            card_union_le _ _
        _ ≤ U.card + U.card := add_le_add card_image_le card_image_le
        _ ≤ 2 * n := by omega
    have h2 : FV.card ≤ 2 * n + 3 := by
      calc FV.card ≤ (insert U (insert Sj (absorptionFamily Rj U))).card + 1 := card_insert_le _ _
        _ ≤ (insert Sj (absorptionFamily Rj U)).card + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ ≤ (absorptionFamily Rj U).card + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ ≤ 2 * n + 3 := by omega
    have : (FV.card : ℝ) ≤ 2 * n + 3 := by exact_mod_cast h2
    linarith
  have hFEcard : (FE.card : ℝ) ≤ (n : ℝ) ^ Real.log n := by
    have : FE.card ≤ n := card_image_le.trans (by rw [card_univ, hV])
    have : (FE.card : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have hM'sys : IsMatchingSystem E (s \ sk) M' := by
    refine ⟨fun i => ⟨fun y hy => ?_, (hM.1 (idx i)).2⟩, fun a b hab => hM.2 (hidx_inj.ne hab)⟩
    have h := Finset.mem_sdiff.1 ((hM.1 (idx i)).1 hy)
    exact Finset.mem_sdiff.2 ⟨h.1, fun h' => h.2 (hsks' h')⟩
  have hM'c : ∀ i, ((covered E (M' i)).card : ℝ) ≤ Real.sqrt β * nk := fun i =>
    (hMc (idx i)).trans hnkβ
  have hM'e : ∀ e ∈ sk, ((univ.filter fun i => (E e ∩ covered E (M' i)).Nonempty).card : ℝ) ≤
      Real.sqrt β * nk := by
    intro e he
    have h1 : (univ.filter fun i => (E e ∩ covered E (M' i)).Nonempty).card ≤
        (univ.filter fun c => (E e ∩ covered E (M c)).Nonempty).card := by
      refine card_le_card_of_injOn idx ?_ hidx_inj.injOn
      intro i hi
      rw [mem_coe, mem_filter] at hi ⊢
      exact ⟨mem_univ _, hi.2⟩
    have h2 : ((univ.filter fun i => (E e ∩ covered E (M' i)).Nonempty).card : ℝ) ≤
        (univ.filter fun c => (E e ∩ covered E (M c)).Nonempty).card := by exact_mod_cast h1
    linarith [hMe e (hsks' he)]
  obtain ⟨N1, hN1sys, hN1ext, hN1pr, hN1fe⟩ := h81n nk hnk1 (by exact_mod_cast hnkn) V hV ι E s sk
    hlin (hsks'.trans hs') (fun i hi => (hs'R i (hsks' hi)).2) hdegk' FV FE hFEsub hFVcard
    hFEcard M' hM'sys hM'c hM'e
  -- the absorber left for this block
  have hRjsub : Rj ⊆ R := sdiff_subset
  have hRjG : Rj ⊆ twoEdges E s := hRjsub.trans hRG
  have hRdeg : ∀ v, (degree (R \ Rj) v : ℝ) ≤ γ * Fintype.card V := by
    intro v
    have h1 : (R \ Rj).filter (fun e => v ∈ e) ⊆
        ((univ.biUnion N).filter fun y => E y ∈ R ∧ v ∈ E y).image E := by
      intro e he
      obtain ⟨he1, hve⟩ := mem_filter.1 he
      obtain ⟨heR, heRj⟩ := Finset.mem_sdiff.1 he1
      have : e ∈ (univ.biUnion N).image E := by
        by_contra h
        exact heRj (Finset.mem_sdiff.2 ⟨heR, h⟩)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 this
      exact mem_image_of_mem _ (mem_filter.2 ⟨hy, heR, hve⟩)
    have h2 : (degree (R \ Rj) v : ℝ) ≤ ((univ.biUnion N).filter fun y => E y ∈ R ∧ v ∈ E y).card :=
      by exact_mod_cast (card_le_card h1).trans card_image_le
    have h3 : (P : ℝ) ≤ n := by exact_mod_cast hPD.trans hDn
    rw [hV]
    calc (degree (R \ Rj) v : ℝ) ≤ _ := h2
      _ ≤ γ * P := hNR v
      _ ≤ γ * n := mul_le_mul_of_nonneg_left h3 hγ.1.le
  have hRjabs : IsAbsorber E s 𝒱 Rj ρ (10 * (γ / 4)) ξ ε := by
    have h := (obs_7_3 ρ hρ γ hγ ξ hξ ε hε V ι E s 𝒱 R hlin hRabs).2 γ Rj hRjsub hRdeg
    exact h.mono_gamma (by linarith [hγ.1])
  have hN1notR : ∀ i, ∀ y ∈ N1 i, E y ∉ Rj := by
    intro i y hy hyR
    by_cases hyM : y ∈ M' i
    · exact hMR (idx i) y hyM (hRjsub hyR)
    · exact (hs'R y (hsks' ((hN1ext i).2 (Finset.mem_sdiff.2 ⟨hy, hyM⟩)))).1 (hRjsub hyR)
  have habs : ∀ S' : Finset V, S' ⊆ U → S' ∈ FV → ∀ i,
      AbsorbableByPseudorandomness E s (N1 i) Rj S' ρ ε (γ / 4) κ ξ := by
    intro S' hS'U hS'FV i
    refine ⟨𝒱, ⟨hS'U, hRjG, (hN1sys.1 i).1, (hN1sys.1 i).2, hU𝒱, huniv, hRjabs, hN1notR i⟩,
      fun T hT => hN1pr i T ?_⟩
    rw [mem_insert, mem_insert] at hT
    rcases hT with rfl | rfl | hT
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact hS'FV
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hT))
  have hSjU : Sj ⊆ U := sdiff_subset.trans hSU
  have hSjFV : Sj ∈ FV :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hSjc : (1 - 2 * ε) * n < U.card → γ / 4 * n ≤ (Sj.card : ℝ) := by
    intro hlarge
    have hlarge' : (1 - 2 * ε) * Fintype.card V < U.card := by rw [hV]; exact hlarge
    have hB : Bj.card ≤ P := by
      calc Bj.card ≤ ∑ c ∈ univ.filter (fun c : Fin D => (blk c).val < j),
            (U \ covered E (N c)).card := card_biUnion_le
        _ ≤ ∑ _c ∈ univ.filter (fun c : Fin D => (blk c).val < j), 1 :=
            sum_le_sum fun c hc => ((hNnear hlarge').2 c (mem_filter.1 hc).2).1
        _ = P := by simp [hP]
    have h1 : S.card ≤ Sj.card + Bj.card := card_le_card_sdiff_add_card
    have h2 : (S.card : ℝ) ≤ Sj.card + P := by
      have : (S.card : ℝ) ≤ Sj.card + Bj.card := by exact_mod_cast h1
      have : (Bj.card : ℝ) ≤ P := by exact_mod_cast hB
      linarith
    have h3 : (P : ℝ) ≤ D := by exact_mod_cast hPD
    have h4 := hSc hlarge
    nlinarith [hγ.1]
  obtain ⟨N2, hN2sys, hN2ext, hN2perf, hN2near⟩ : ∃ N2 : Fin nk → Finset ι,
      IsMatchingSystem E s N2 ∧ (∀ i, N1 i ⊆ N2 i ∧ ∀ y ∈ N2 i \ N1 i, E y ∈ Rj) ∧
      ((U.card : ℝ) ≤ (1 - 2 * ε) * n → PerfectCoverage E N2 U) ∧
      ((1 - 2 * ε) * n < U.card → NearlyPerfectCoverage E N2 U Sj) := by
    by_cases hsmall : (U.card : ℝ) ≤ n / 100
    · obtain ⟨N2, h1, h2, h3⟩ := h76n V hV ι E s hlin Rj hRjG nk hnkκ N1 hN1sys
        (habs ∅ (empty_subset _) (mem_insert_self _ _)) hsmall
      exact ⟨N2, h1, h2, fun _ => h3, fun _ => h3.nearlyPerfectCoverage Sj⟩
    · obtain ⟨N2, h1, h2, h3, h4⟩ := h77n V hV ι E s hlin Rj hRjG Sj hSjU hSjc nk hnkκ N1
        hN1sys (habs Sj hSjU hSjFV) (le_of_lt (not_le.1 hsmall))
      exact ⟨N2, h1, h2, h3, h4⟩
  -- counting at a vertex
  have hN1notR' : ∀ i, ∀ y ∈ N1 i, E y ∉ R := by
    intro i y hy hyR
    by_cases hyM : y ∈ M' i
    · exact hMR (idx i) y hyM hyR
    · exact (hs'R y (hsks' ((hN1ext i).2 (Finset.mem_sdiff.2 ⟨hy, hyM⟩)))).1 hyR
  have hnk0 : (0 : ℝ) ≤ nk := Nat.cast_nonneg _
  have h54 : (1 + Real.sqrt β) * nk ≤ 5 / 4 * nk := by
    have := mul_le_mul_of_nonneg_right hβ4 hnk0
    linarith
  have hFw : ∀ w, (((sk.filter fun y => w ∈ E y) \ univ.biUnion N1).card : ℝ) ≤ γ * nk / 2 := by
    intro w
    have h := hN1fe (sk.filter fun y => w ∈ E y) (mem_image_of_mem _ (mem_univ w))
    have hF : ((sk.filter fun y => w ∈ E y).card : ℝ) ≤ (1 + Real.sqrt β) * nk := by
      have := (abs_le.1 (hdegk' w)).2
      have h' : (mdegree E sk w : ℝ) = (sk.filter fun y => w ∈ E y).card := rfl
      linarith
    have hmax : max ((sk.filter fun y => w ∈ E y).card : ℝ) nk ≤ (1 + Real.sqrt β) * nk :=
      max_le hF (by nlinarith)
    have h1 : γ / 4 * ((sk.filter fun y => w ∈ E y).card : ℝ) ≤ γ / 4 * (5 / 4 * nk) :=
      mul_le_mul_of_nonneg_left (hF.trans h54) (by linarith [hγ.1])
    have h2 : κ * max ((sk.filter fun y => w ∈ E y).card : ℝ) nk ≤ γ / 16 * (5 / 4 * nk) :=
      mul_le_mul hκγ (hmax.trans h54) (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
        (by linarith [hγ.1])
    linarith
  have hmiss : ∀ w, ((univ.filter fun i => w ∉ covered E (N1 i)).card : ℝ) ≤ γ * nk := by
    intro w
    set F := sk.filter fun y => w ∈ E y with hFdef
    have hcov : (F ∩ univ.biUnion N1).card ≤
        (univ.filter fun i => w ∈ covered E (N1 i)).card := by
      have hsub : F ∩ univ.biUnion N1 ⊆ (univ.filter fun i => w ∈ covered E (N1 i)).biUnion
          fun i => (N1 i).filter fun y => w ∈ E y := by
        intro y hy
        obtain ⟨hyF, hyN⟩ := mem_inter.1 hy
        obtain ⟨i, -, hyi⟩ := mem_biUnion.1 hyN
        have hw : w ∈ E y := (mem_filter.1 hyF).2
        exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, mem_covered.2 ⟨y, hyi, hw⟩⟩,
          mem_filter.2 ⟨hyi, hw⟩⟩
      calc (F ∩ univ.biUnion N1).card ≤ _ := card_le_card hsub
        _ ≤ ∑ i ∈ univ.filter (fun i => w ∈ covered E (N1 i)),
            ((N1 i).filter fun y => w ∈ E y).card := card_biUnion_le
        _ ≤ ∑ _i ∈ univ.filter (fun i => w ∈ covered E (N1 i)), 1 :=
            sum_le_sum fun i _ => (hN1sys.1 i).2.card_filter_mem_le_one w
        _ = _ := by simp
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin nk)))
      (fun i => w ∈ covered E (N1 i))
    rw [card_univ, Fintype.card_fin] at hsplit
    have hFsplit := card_sdiff_add_card_inter F (univ.biUnion N1)
    have hFlo : (1 - Real.sqrt β) * nk ≤ (F.card : ℝ) := by
      have := (abs_le.1 (hdegk' w)).1
      have h' : (mdegree E sk w : ℝ) = F.card := rfl
      linarith
    have h1 : ((univ.filter fun i => w ∈ covered E (N1 i)).card : ℝ) +
        (univ.filter fun i => w ∉ covered E (N1 i)).card = nk := by exact_mod_cast hsplit
    have h2 : ((F \ univ.biUnion N1).card : ℝ) + (F ∩ univ.biUnion N1).card = F.card := by
      exact_mod_cast hFsplit
    have h3 : ((F ∩ univ.biUnion N1).card : ℝ) ≤
        (univ.filter fun i => w ∈ covered E (N1 i)).card := by exact_mod_cast hcov
    have h4 := hFw w
    have h5 : Real.sqrt β * nk ≤ γ / 2 * nk := mul_le_mul_of_nonneg_right hβγ hnk0
    linarith
  -- the new state
  have hmemIk : ∀ c, c ∈ Ik ↔ blk c = k := fun c => by simp [hIk]
  set Nn : Fin D → Finset ι := fun c =>
    if h : blk c = k then N2 (eI ⟨c, (hmemIk c).2 h⟩) else N c with hNn
  have hNn_in : ∀ c (h : blk c = k), Nn c = N2 (eI ⟨c, (hmemIk c).2 h⟩) := fun c h => by
    simp [hNn, h]
  have hNn_out : ∀ c, blk c ≠ k → Nn c = N c := fun c h => by simp [hNn, h]
  have hNn_idx : ∀ i, Nn (idx i) = N2 i := fun i => by
    rw [hNn_in _ (hidx_blk i)]
    exact congrArg N2 (heI_idx i)
  have hin : ∀ c, blk c = k → ∃ i, idx i = c ∧ Nn c = N2 i := fun c h =>
    ⟨eI ⟨c, (hmemIk c).2 h⟩, hidx_eI c _, hNn_in c h⟩
  have hNblk : ∀ c, blk c = k → N c = M c := fun c h => hNun c (by rw [(hblkk c).1 h])
  have hN2M : ∀ i, M (idx i) ⊆ N2 i := fun i => (hN1ext i).1.trans (hN2ext i).1
  have hN2new : ∀ i y, y ∈ N2 i → y ∉ M (idx i) → y ∈ sk ∨ E y ∈ Rj := by
    intro i y hy hyM
    by_cases h : y ∈ N1 i
    · exact Or.inl ((hN1ext i).2 (Finset.mem_sdiff.2 ⟨h, hyM⟩))
    · exact Or.inr ((hN2ext i).2 y (Finset.mem_sdiff.2 ⟨hy, h⟩))
  have hN2notN : ∀ i y, y ∈ N2 i → y ∉ M (idx i) → ∀ d, y ∉ N d := by
    intro i y hy hyM d hyd
    rcases hN2new i y hy hyM with hysk | hyR
    · have hp : part y = k := (mem_filter.1 hysk).2
      by_cases hyMd : y ∈ M d
      · exact (Finset.mem_sdiff.1 ((hM.1 d).1 hyMd)).2 (hsks' hysk)
      · rcases hNnew d y (Finset.mem_sdiff.2 ⟨hyd, hyMd⟩) with ⟨-, hlt⟩ | hR
        · rw [hp] at hlt
          exact absurd hlt (lt_irrefl _)
        · exact (hs'R y (hsks' hysk)).1 hR
    · exact (Finset.mem_sdiff.1 hyR).2 (mem_image_of_mem E (mem_biUnion.2 ⟨d, mem_univ _, hyd⟩))
  have hNnsys : IsMatchingSystem E s Nn := by
    refine ⟨fun c => ?_, fun c d hcd => ?_⟩
    · by_cases h : blk c = k
      · rw [hNn_in c h]
        exact hN2sys.1 _
      · rw [hNn_out c h]
        exact hNsys.1 c
    · change Disjoint (Nn c) (Nn d)
      have key : ∀ c d, c ≠ d → blk c = k → blk d ≠ k → Disjoint (Nn c) (Nn d) := by
        intro c d hcd hc hd
        obtain ⟨i, hic, hci⟩ := hin c hc
        rw [hci, hNn_out d hd, disjoint_left]
        intro y hy hyd
        by_cases hyM : y ∈ M (idx i)
        · rw [hic] at hyM
          exact disjoint_left.1 (hNsys.2 hcd) (hMN c hyM) hyd
        · exact hN2notN i y hy hyM d hyd
      by_cases hc : blk c = k <;> by_cases hd : blk d = k
      · obtain ⟨i, hic, hci⟩ := hin c hc
        obtain ⟨i', hid, hdi'⟩ := hin d hd
        rw [hci, hdi']
        exact hN2sys.2 fun h => hcd (by rw [← hic, ← hid, h])
      · exact key c d hcd hc hd
      · exact (key d c (Ne.symm hcd) hd hc).symm
      · rw [hNn_out c hc, hNn_out d hd]
        exact hNsys.2 hcd
  have hMNn : ∀ c, M c ⊆ Nn c := by
    intro c
    by_cases h : blk c = k
    · obtain ⟨i, hic, hci⟩ := hin c h
      rw [hci, ← hic]
      exact hN2M i
    · rw [hNn_out c h]
      exact hMN c
  have hNnnew : ∀ c, ∀ y ∈ Nn c \ M c, (y ∈ s' ∧ (part y).val < j + 1) ∨ E y ∈ R := by
    intro c y hy
    obtain ⟨hyN, hyM⟩ := Finset.mem_sdiff.1 hy
    by_cases h : blk c = k
    · obtain ⟨i, hic, hci⟩ := hin c h
      rw [hci] at hyN
      rw [← hic] at hyM
      rcases hN2new i y hyN hyM with hysk | hyR
      · have hp : part y = k := (mem_filter.1 hysk).2
        refine Or.inl ⟨hsks' hysk, ?_⟩
        rw [hp]
        exact Nat.lt_succ_self j
      · exact Or.inr (hRjsub hyR)
    · rw [hNn_out c h] at hyN
      rcases hNnew c y (Finset.mem_sdiff.2 ⟨hyN, hyM⟩) with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr h3
  have hNnun : ∀ c, j + 1 ≤ (blk c).val → Nn c = M c := by
    intro c hc
    have h : blk c ≠ k := fun h => by
      rw [(hblkk c).1 h] at hc
      omega
    rw [hNn_out c h]
    exact hNun c (by omega)
  have hNnR : ∀ w, (((univ.biUnion Nn).filter fun y => E y ∈ R ∧ w ∈ E y).card : ℝ) ≤
      γ * ((univ.filter fun c => (blk c).val < j + 1).card : ℝ) := by
    intro w
    have hsub : (univ.biUnion Nn).filter (fun y => E y ∈ R ∧ w ∈ E y) ⊆
        ((univ.biUnion N).filter fun y => E y ∈ R ∧ w ∈ E y) ∪
          (univ.filter fun i => w ∉ covered E (N1 i)).biUnion
            fun i => (N2 i).filter fun y => w ∈ E y := by
      intro y hy
      obtain ⟨hyU, hyR, hwy⟩ := mem_filter.1 hy
      obtain ⟨c, -, hyc⟩ := mem_biUnion.1 hyU
      by_cases h : blk c = k
      · obtain ⟨i, -, hci⟩ := hin c h
        rw [hci] at hyc
        refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, fun hw => ?_⟩,
          mem_filter.2 ⟨hyc, hwy⟩⟩)
        obtain ⟨y', hy', hwy'⟩ := mem_covered.1 hw
        have hne : y ≠ y' := fun h => hN1notR' i y' hy' (h ▸ hyR)
        exact disjoint_left.1 ((hN2sys.1 i).2 hyc ((hN2ext i).1 hy') hne) hwy hwy'
      · rw [hNn_out c h] at hyc
        exact mem_union_left _ (mem_filter.2 ⟨mem_biUnion.2 ⟨c, mem_univ _, hyc⟩, hyR, hwy⟩)
    have h3 : ((univ.filter fun i => w ∉ covered E (N1 i)).biUnion
        fun i => (N2 i).filter fun y => w ∈ E y).card ≤
          (univ.filter fun i => w ∉ covered E (N1 i)).card := by
      calc _ ≤ ∑ i ∈ univ.filter (fun i => w ∉ covered E (N1 i)),
            ((N2 i).filter fun y => w ∈ E y).card := card_biUnion_le
        _ ≤ ∑ _i ∈ univ.filter (fun i => w ∉ covered E (N1 i)), 1 :=
            sum_le_sum fun i _ => (hN2sys.1 i).2.card_filter_mem_le_one w
        _ = _ := by simp
    have h4 : (((univ.biUnion Nn).filter fun y => E y ∈ R ∧ w ∈ E y).card : ℝ) ≤
        ((univ.biUnion N).filter fun y => E y ∈ R ∧ w ∈ E y).card +
          (univ.filter fun i => w ∉ covered E (N1 i)).card := by
      exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left h3 _))
    rw [hPnext]
    push_cast
    linarith [hNR w, hmiss w]
  have hNNn : ∀ c, N c ⊆ Nn c := by
    intro c
    by_cases h : blk c = k
    · rw [hNblk c h]
      exact hMNn c
    · rw [hNn_out c h]
  have hNns' : ∀ w, (((s'.filter fun y => w ∈ E y ∧ (part y).val < j + 1) \
      univ.biUnion Nn).card : ℝ) ≤
        γ * ((univ.filter fun c => (blk c).val < j + 1).card : ℝ) / 2 := by
    intro w
    have hsub : (s'.filter fun y => w ∈ E y ∧ (part y).val < j + 1) \ univ.biUnion Nn ⊆
        ((s'.filter fun y => w ∈ E y ∧ (part y).val < j) \ univ.biUnion N) ∪
          ((sk.filter fun y => w ∈ E y) \ univ.biUnion N1) := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨hys', hwy, hpy⟩ := mem_filter.1 hy1
      by_cases hlt : (part y).val < j
      · refine mem_union_left _ (Finset.mem_sdiff.2 ⟨mem_filter.2 ⟨hys', hwy, hlt⟩,
          fun h => hy2 ?_⟩)
        obtain ⟨c, -, hc⟩ := mem_biUnion.1 h
        exact mem_biUnion.2 ⟨c, mem_univ _, hNNn c hc⟩
      · have hp : part y = k := Fin.ext (show (part y).val = j by omega)
        refine mem_union_right _ (Finset.mem_sdiff.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨hys', hp⟩,
          hwy⟩, fun h => hy2 ?_⟩)
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
        refine mem_biUnion.2 ⟨idx i, mem_univ _, ?_⟩
        rw [hNn_idx]
        exact (hN2ext i).1 hi
    have h2 : (((s'.filter fun y => w ∈ E y ∧ (part y).val < j + 1) \
        univ.biUnion Nn).card : ℝ) ≤
          ((s'.filter fun y => w ∈ E y ∧ (part y).val < j) \ univ.biUnion N).card +
            ((sk.filter fun y => w ∈ E y) \ univ.biUnion N1).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    rw [hPnext]
    push_cast
    linarith [hNs' w, hFw w]
  have hNnperf : (U.card : ℝ) ≤ (1 - 2 * ε) * Fintype.card V →
      ∀ c, (blk c).val < j + 1 → U ⊆ covered E (Nn c) := by
    intro hsmall c hc
    by_cases h : blk c = k
    · obtain ⟨i, -, hci⟩ := hin c h
      rw [hci]
      exact hN2perf (by rw [← hV]; exact hsmall) i
    · rw [hNn_out c h]
      exact hNperf hsmall c (by have := (hblkk c).not.1 h; omega)
  have hNnnear : (1 - 2 * ε) * Fintype.card V < U.card →
      (∀ u ∈ U, (univ.filter fun c => (blk c).val < j + 1 ∧ u ∉ covered E (Nn c)).card ≤ 1) ∧
      ∀ c, (blk c).val < j + 1 → (U \ covered E (Nn c)).card ≤ 1 ∧
        U \ covered E (Nn c) ⊆ S := by
    intro hlarge
    have hlarge' : (1 - 2 * ε) * n < U.card := by rw [← hV]; exact hlarge
    obtain ⟨hold1, hold2⟩ := hNnear hlarge
    obtain ⟨hnew1, hnew2⟩ := hN2near hlarge'
    refine ⟨fun u hu => ?_, fun c hc => ?_⟩
    · have hsub : (univ.filter fun c => (blk c).val < j + 1 ∧ u ∉ covered E (Nn c)) ⊆
          (univ.filter fun c => (blk c).val < j ∧ u ∉ covered E (N c)) ∪
            (univ.filter fun i => u ∉ covered E (N2 i)).image idx := by
        intro c hc'
        obtain ⟨-, hc1, hc2⟩ := mem_filter.1 hc'
        by_cases h : blk c = k
        · obtain ⟨i, hic, hci⟩ := hin c h
          rw [hci] at hc2
          exact mem_union_right _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hc2⟩, hic⟩)
        · rw [hNn_out c h] at hc2
          exact mem_union_left _ (mem_filter.2 ⟨mem_univ _,
            by have := (hblkk c).not.1 h; omega, hc2⟩)
      by_cases hex : ∃ i, u ∉ covered E (N2 i)
      · obtain ⟨i, hi⟩ := hex
        have huS : u ∈ Sj := (hnew2 i).2 (Finset.mem_sdiff.2 ⟨hu, hi⟩)
        have hA : (univ.filter fun c => (blk c).val < j ∧ u ∉ covered E (N c)) = ∅ := by
          refine filter_false_of_mem fun c _ hc' => ?_
          exact (Finset.mem_sdiff.1 huS).2 (mem_biUnion.2 ⟨c, mem_filter.2 ⟨mem_univ _, hc'.1⟩,
            Finset.mem_sdiff.2 ⟨hu, hc'.2⟩⟩)
        rw [hA, empty_union] at hsub
        exact (card_le_card hsub).trans (card_image_le.trans (hnew1 u hu))
      · simp only [not_exists, not_not] at hex
        have hB : (univ.filter fun i => u ∉ covered E (N2 i)) = ∅ :=
          filter_false_of_mem fun i _ h => h (hex i)
        rw [hB, image_empty, union_empty] at hsub
        exact (card_le_card hsub).trans (hold1 u hu)
    · by_cases h : blk c = k
      · obtain ⟨i, -, hci⟩ := hin c h
        rw [hci]
        exact ⟨(hnew2 i).1, (hnew2 i).2.trans sdiff_subset⟩
      · rw [hNn_out c h]
        exact hold2 c (by have := (hblkk c).not.1 h; omega)
  exact ⟨Nn, hNnsys, hMNn, hNnnew, hNnun, hNnR, hNns', hNnperf, hNnnear⟩

/-- **Residue classes, upper bound.** For $t > 0$, at most $\lfloor m/t \rfloor + 1$ of the
numbers $0, \dots, m - 1$ are congruent to $j$ modulo $t$. -/
private theorem card_filter_mod_le {m t j : ℕ} :
    ((univ : Finset (Fin m)).filter fun x => x.val % t = j).card ≤ m / t + 1 := by
  calc ((univ : Finset (Fin m)).filter fun x => x.val % t = j).card
      ≤ (univ : Finset (Fin (m / t + 1))).card := by
        refine card_le_card_of_injOn (fun x => (⟨x.val / t, ?_⟩ : Fin (m / t + 1))) ?_ ?_
        · exact Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)
        · intro x _
          exact mem_coe.2 (mem_univ _)
        · intro x hx y hy h
          rw [mem_coe, mem_filter] at hx hy
          simp only [Fin.mk.injEq] at h
          apply Fin.ext
          rw [← Nat.div_add_mod x.val t, ← Nat.div_add_mod y.val t, h, hx.2, hy.2]
    _ = m / t + 1 := by simp

/-- **Final state.** After all $K$ blocks, a state gives the conclusion of Lemma 8.2. -/
private theorem colouringInv_final {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {D K : ℕ}
    {E : ι → Finset V} {s s' : Finset ι} {R : Finset (Finset V)} {U S : Finset V}
    {M : Fin D → Finset ι} {part : ι → Fin K} {blk : Fin D → Fin K} {γ ε : ℝ}
    {N : Fin D → Finset ι} (hN : ColouringInv E s s' R U S M part blk γ ε K N) :
    IsMatchingSystem E s N ∧ (∀ i, M i ⊆ N i ∧ ∀ j ∈ N i \ M i, j ∈ s' ∨ E j ∈ R) ∧
      (∀ w, (((univ.biUnion N).filter fun j => E j ∈ R ∧ w ∈ E j).card : ℝ) ≤ γ * D ∧
        (((s'.filter fun j => w ∈ E j) \ univ.biUnion N).card : ℝ) ≤ γ * D) ∧
      ((U.card : ℝ) ≤ (1 - 2 * ε) * Fintype.card V → PerfectCoverage E N U) ∧
      ((1 - 2 * ε) * Fintype.card V < U.card → NearlyPerfectCoverage E N U S) := by
  obtain ⟨hNsys, hMN, hNnew, -, hNR, hNs', hNperf, hNnear⟩ := hN
  have hall : (univ.filter fun c : Fin D => (blk c).val < K) = univ :=
    filter_true_of_mem fun c _ => (blk c).isLt
  have hD : ((univ.filter fun c : Fin D => (blk c).val < K).card : ℝ) = D := by
    rw [hall, card_univ, Fintype.card_fin]
  refine ⟨hNsys, fun i => ⟨hMN i, fun j hj => ?_⟩, fun w => ⟨?_, ?_⟩,
    fun h c => hNperf h c (blk c).isLt, fun h => ⟨fun u hu => ?_, fun c => ?_⟩⟩
  · rcases hNnew i j hj with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · rw [← hD]
    exact hNR w
  · have h1 : (s'.filter fun j => w ∈ E j) = s'.filter fun j => w ∈ E j ∧ (part j).val < K := by
      ext j
      simp
    have h2 := hNs' w
    rw [hD] at h2
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  · have h1 : (univ.filter fun c => u ∉ covered E (N c)) =
        univ.filter fun c => (blk c).val < K ∧ u ∉ covered E (N c) := by
      ext c
      simp
    rw [h1]
    exact (hNnear h).1 u hu
  · exact (hNnear h).2 c (blk c).isLt

/-- **The main colouring lemma for fixed constants.** Let $n$, $D$, $K$, $r$ be integers and
$\rho, \varepsilon, \gamma, \kappa, \xi, \beta$ reals with $\rho, \varepsilon, \gamma, \xi \in
(0, 1)$, $0 < \kappa \le \gamma/16$, $\beta > 0$, $\sqrt\beta \le \gamma/2$, $\sqrt\beta \le 1/4$,
$K > 0$, $K \ge 2/\kappa$, $\sqrt\beta \le 1/(2K)$, $4K \le D \le n$,
$n^{1/2} \le D/(2K)$, $\kappa n \ge 2$, $2n + 3 \le n^{\log n}$ ($\log$ the natural logarithm)
and $2nK \exp\bigl(-\beta^2 (D/(2K))^2 / D\bigr) < 1$. Assume the following instances, for
this $n$, of results of Kang, Kelly, Kühn, Methuku and Osthus, with $G$, $U$, $d_{s'}$ and
$V(M)$ as below.

* Lemma 8.1 with constants $\kappa$, $\gamma/4$, $r$, $\sqrt\beta$: for every integer $D'$ with
  $n^{1/2} \le D' \le n$ and all data as in Lemma 8.1 on a set of $n$ vertices (with
  $\sqrt\beta$ in place of $\beta$ and $D'$ in place of $D$), there are pairwise disjoint
  matchings $N_1, \dots, N_{D'} \subseteq s$ with $M_i \subseteq N_i$,
  $N_i \setminus M_i \subseteq s'$, $\bigl||F \setminus V(N_i)| - \tfrac{\gamma}{4}|F|\bigr| \le
  \kappa n$ for $F \in \mathcal F_V$, and $|F \setminus \bigcup_j N_j| \le \tfrac{\gamma}{4}|F|
  + \kappa \max(|F|, D')$ for $F \in \mathcal F_E$.
* Lemma 7.6 with constants $\rho, \varepsilon, \gamma/4, \kappa, \xi$: for every linear
  multi-hypergraph on a set of $n$ vertices, every $R \subseteq E(G)$, every integer
  $k \le \kappa n$ and pairwise disjoint matchings $N_1, \dots, N_k$ each with
  $(H, N_i, R, \emptyset)$ $(\rho, \varepsilon, \gamma/4, \kappa, \xi)$-absorbable by
  pseudorandomness (Definition 7.5 of the paper), if $|U| \le n/100$ there are pairwise
  disjoint matchings $N'_i \supseteq N_i$ whose new edges are in $R$ and which all cover $U$.
* Lemma 7.7 with the same constants: as for Lemma 7.6, but for $S \subseteq U$ with
  $|S| \ge \gamma n/4$ if $|U| > (1 - 2\varepsilon) n$, each $(H, N_i, R, S)$ absorbable by
  pseudorandomness and $|U| \ge n/100$, giving perfect coverage of $U$ if
  $|U| \le (1 - 2\varepsilon) n$ and nearly-perfect coverage of $U$ with defects in $S$
  otherwise.

Let $H = (E_i)_{i \in s}$ be a linear multi-hypergraph on a set $V$ of $n$ vertices: a family
of subsets of $V$ indexed by a finite set $s$ with $|E_i \cap E_j| \le 1$ for distinct
$i, j \in s$. Write $G$ for the graph of the two-vertex edges of $H$, $U$ for the set of vertices
of degree at least $(1 - \varepsilon) n$ in $G$, $d_{s'}(w)$ for the number of $i \in s'$ with
$w \in E_i$, and $V(M) = \bigcup_{j \in M} E_j$ for a set $M$ of indices. Matchings are sets of
indices whose edges are pairwise disjoint, and an edge $E_j$ is in $R$ when its vertex set is an
edge of the graph $R$. Suppose that

* (C1) $S \subseteq U$, with $|S| \ge D + \gamma n$ if $|U| > (1 - 2\varepsilon) n$;
* (C2) $R \subseteq E(G)$ is a $(\rho, \gamma, \xi, \varepsilon)$-absorber (Definition 7.2 of the
  paper) for some family $\mathcal V$ of vertex sets with $U, V \in \mathcal V$;
* (C3) $s' \subseteq s$, and for $i \in s'$ the edge $E_i$ is not in $R$ and has at most $r$
  vertices; $|d_{s'}(w) - D| \le \beta D$ for every $w \in V$;
* (C4) $M_1, \dots, M_D \subseteq s \setminus s'$ are pairwise disjoint matchings with no edge in
  $R$ and $|V(M_i)| \le \beta D$, such that every $E_e$, $e \in s'$, meets $V(M_i)$ for at most
  $\beta D$ indices $i$.

Then there are pairwise disjoint matchings $N_1, \dots, N_D \subseteq s$ such that

* (8.2.1) $M_i \subseteq N_i$, and every $j \in N_i \setminus M_i$ lies in $s'$ or has $E_j$ in
  $R$;
* (8.2.2) for every vertex $w$, at most $\gamma D$ indices $j \in \bigcup_k N_k$ have $E_j$ in
  $R$ and $w \in E_j$, and at most $\gamma D$ indices $j \in s' \setminus \bigcup_k N_k$ have
  $w \in E_j$;
* (8.2.3) if $|U| \le (1 - 2\varepsilon) n$, every $N_i$ covers $U$ (perfect coverage);
  otherwise every vertex of $U$ is missed by at most one $N_i$, and every $N_i$ misses at most
  one vertex of $U$, which lies in $S$ (nearly-perfect coverage with defects in $S$).

This deterministic core of Lemma 8.2 is derived here; it does not need $D \ge n^{2/3}$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 8.2. -/
theorem colouring_core {n D K r : ℕ} {ρ ε γ κ ξ β : ℝ}
    (h81n : ∀ D : ℕ, (n : ℝ) ^ (1 / 2 : ℝ) ≤ D → D ≤ n →
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s s' : Finset ι), IsLinearFam E s →
        s' ⊆ s → (∀ i ∈ s', (E i).card ≤ r) →
        (∀ w, |(mdegree E s' w : ℝ) - D| ≤ Real.sqrt β * D) →
      ∀ (FV : Finset (Finset V)) (FE : Finset (Finset ι)), (∀ F ∈ FE, F ⊆ s') →
        (FV.card : ℝ) ≤ (n : ℝ) ^ Real.log n → (FE.card : ℝ) ≤ (n : ℝ) ^ Real.log n →
      ∀ M : Fin D → Finset ι, IsMatchingSystem E (s \ s') M →
        (∀ i, ((covered E (M i)).card : ℝ) ≤ Real.sqrt β * D) →
        (∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
          Real.sqrt β * D) →
      ∃ N : Fin D → Finset ι, IsMatchingSystem E s N ∧
        (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ s') ∧ (∀ i, IsPseudorandom E (N i) FV (γ / 4) κ) ∧
        ∀ F ∈ FE, ((F \ univ.biUnion N).card : ℝ) ≤
          γ / 4 * F.card + κ * max (F.card : ℝ) D)
    (h76n : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
      ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
      ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
        (∀ i, AbsorbableByPseudorandomness E s (N i) R ∅ ρ ε (γ / 4) κ ξ) →
        ((nearFullVerts E s ε).card : ℝ) ≤ n / 100 →
      ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
        (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
        PerfectCoverage E N' (nearFullVerts E s ε))
    (h77n : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
      ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
      ∀ S : Finset V, S ⊆ nearFullVerts E s ε →
        ((1 - 2 * ε) * n < (nearFullVerts E s ε).card → γ / 4 * n ≤ (S.card : ℝ)) →
      ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
        (∀ i, AbsorbableByPseudorandomness E s (N i) R S ρ ε (γ / 4) κ ξ) →
        (n : ℝ) / 100 ≤ (nearFullVerts E s ε).card →
      ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
        (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
        (((nearFullVerts E s ε).card : ℝ) ≤ (1 - 2 * ε) * n →
          PerfectCoverage E N' (nearFullVerts E s ε)) ∧
        ((1 - 2 * ε) * n < (nearFullVerts E s ε).card →
          NearlyPerfectCoverage E N' (nearFullVerts E s ε) S))
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκγ : κ ≤ γ / 16) (hβ0 : 0 < β)
    (hβγ : Real.sqrt β ≤ γ / 2) (hβ4 : Real.sqrt β ≤ 1 / 4) (hK0 : 0 < K)
    (hKκ : 2 / κ ≤ (K : ℝ)) (hβK : Real.sqrt β ≤ 1 / (2 * K))
    (hD4K : 4 * (K : ℝ) ≤ D) (hDn : D ≤ n) (hDsq : (n : ℝ) ^ (1 / 2 : ℝ) ≤ D / (2 * K))
    (hκn : 2 ≤ κ * n) (hFVn : 2 * (n : ℝ) + 3 ≤ (n : ℝ) ^ Real.log n)
    (hexp : 2 * n * K * Real.exp (-(β ^ 2 * (D / (2 * K)) ^ 2 / D)) < 1)
    {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V = n)
    {ι : Type} [DecidableEq ι] (E : ι → Finset V) (s : Finset ι) (hlin : IsLinearFam E s)
    (S : Finset V) (hSU : S ⊆ nearFullVerts E s ε)
    (hSc : (1 - 2 * ε) * n < (nearFullVerts E s ε).card → D + γ * n ≤ (S.card : ℝ))
    (R 𝒱 : Finset (Finset V)) (hRG : R ⊆ twoEdges E s) (hU𝒱 : nearFullVerts E s ε ∈ 𝒱)
    (huniv : univ ∈ 𝒱) (hRabs : IsAbsorber E s 𝒱 R ρ γ ξ ε)
    (s' : Finset ι) (hs' : s' ⊆ s) (hs'R : ∀ i ∈ s', E i ∉ R ∧ (E i).card ≤ r)
    (hdeg : ∀ w, |(mdegree E s' w : ℝ) - D| ≤ β * D)
    (M : Fin D → Finset ι) (hM : IsMatchingSystem E (s \ s') M)
    (hMR : ∀ i, ∀ j ∈ M i, E j ∉ R) (hMc : ∀ i, ((covered E (M i)).card : ℝ) ≤ β * D)
    (hMe : ∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
      β * D) :
    ∃ N : Fin D → Finset ι, IsMatchingSystem E s N ∧
      (∀ i, M i ⊆ N i ∧ ∀ j ∈ N i \ M i, j ∈ s' ∨ E j ∈ R) ∧
      (∀ w, (((univ.biUnion N).filter fun j => E j ∈ R ∧ w ∈ E j).card : ℝ) ≤ γ * D ∧
        (((s'.filter fun j => w ∈ E j) \ univ.biUnion N).card : ℝ) ≤ γ * D) ∧
      (((nearFullVerts E s ε).card : ℝ) ≤ (1 - 2 * ε) * n →
        PerfectCoverage E N (nearFullVerts E s ε)) ∧
      ((1 - 2 * ε) * n < (nearFullVerts E s ε).card →
        NearlyPerfectCoverage E N (nearFullVerts E s ε) S) := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hDpos : (0 : ℝ) < D := by linarith
  have hD0 : 0 < D := by exact_mod_cast hDpos
  have hsβ0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hββ : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
  -- the colour blocks
  set blk : Fin D → Fin K := fun c => ⟨c.val % K, Nat.mod_lt _ hK0⟩ with hblk
  have hblkcard : ∀ k : Fin K, (univ.filter fun c => blk c = k).card =
      ((univ : Finset (Fin D)).filter fun x => x.val % K = k.val).card := by
    intro k
    congr 1
  have hq1 : (D : ℝ) / K - 1 ≤ ((D / K : ℕ) : ℝ) := by
    have h := Nat.div_add_mod D K
    have h' := Nat.mod_lt D hK0
    have : D < K * (D / K + 1) := by nlinarith
    have h2 : (D : ℝ) < K * (((D / K : ℕ) : ℝ) + 1) := by exact_mod_cast this
    have h3 : (D : ℝ) / K < ((D / K : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hKr]
      linarith
    linarith
  have hq2 : ((D / K : ℕ) : ℝ) ≤ (D : ℝ) / K := Nat.cast_div_le
  have hnklo : ∀ k : Fin K, (D : ℝ) / (2 * K) ≤ (univ.filter fun c => blk c = k).card := by
    intro k
    have h1 : ((D / K : ℕ) : ℝ) ≤ (univ.filter fun c => blk c = k).card := by
      rw [hblkcard]
      exact_mod_cast div_le_card_filter_mod hK0 k.isLt
    have h2 : (D : ℝ) / (2 * K) + 1 ≤ D / K := by
      have : (D : ℝ) / K = D / (2 * K) + D / (2 * K) := by field_simp; ring
      have h4 : (2 : ℝ) ≤ D / (2 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    linarith
  have hnkhi : ∀ k : Fin K, ((univ.filter fun c => blk c = k).card : ℝ) ≤ D / K + 1 := by
    intro k
    have h1 : ((univ.filter fun c => blk c = k).card : ℝ) ≤ ((D / K : ℕ) : ℝ) + 1 := by
      rw [hblkcard]
      exact_mod_cast card_filter_mod_le (m := D) (t := K) (j := k.val)
    linarith
  have hnk : ∀ k, (n : ℝ) ^ (1 / 2 : ℝ) ≤ (univ.filter fun c => blk c = k).card ∧
      ((univ.filter fun c => blk c = k).card : ℝ) ≤ κ * n ∧
      β * D ≤ Real.sqrt β * (univ.filter fun c => blk c = k).card := by
    intro k
    refine ⟨hDsq.trans (hnklo k), (hnkhi k).trans ?_, ?_⟩
    · have h1 : (D : ℝ) / K ≤ κ / 2 * D := by
        rw [div_le_iff₀ hKr]
        have : 2 ≤ κ * K := by rw [div_le_iff₀ hκ0] at hKκ; linarith
        nlinarith
      have h2 : κ / 2 * (D : ℝ) ≤ κ / 2 * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hDn)
        (by linarith)
      linarith
    · have h1 : Real.sqrt β * (D / (2 * K)) ≤
          Real.sqrt β * (univ.filter fun c => blk c = k).card :=
        mul_le_mul_of_nonneg_left (hnklo k) hsβ0
      have h3 : Real.sqrt β * D ≤ D / (2 * K) := by
        calc Real.sqrt β * D ≤ 1 / (2 * K) * D := mul_le_mul_of_nonneg_right hβK hDpos.le
          _ = D / (2 * K) := by ring
      have h2 : β * D ≤ Real.sqrt β * (D / (2 * K)) := by
        calc β * D = Real.sqrt β * (Real.sqrt β * D) := by rw [← mul_assoc, hββ]
          _ ≤ Real.sqrt β * (D / (2 * K)) := mul_le_mul_of_nonneg_left h3 hsβ0
      linarith
  -- the random partition of `H'`
  have hdeg2 : ∀ w, (mdegree E s' w : ℝ) ≤ 2 * D := fun w => by
    have := (abs_le.1 (hdeg w)).2
    have : β ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨part, hpart0⟩ := exists_degree_partition E s' hD0 blk hβ0 (by positivity) hnklo hdeg2
    (by rw [hV]; exact hexp)
  have hpart : ∀ w k, |((s'.filter fun y => w ∈ E y ∧ part y = k).card : ℝ) -
      (univ.filter fun c => blk c = k).card| ≤
        Real.sqrt β * (univ.filter fun c => blk c = k).card := by
    intro w k
    set nk := ((univ.filter fun c => blk c = k).card : ℝ) with hnkdef
    have hnk0 : 0 ≤ nk := Nat.cast_nonneg _
    have h1 := hpart0 w k
    have h2 : |(mdegree E s' w : ℝ) * nk / D - nk| ≤ β * nk := by
      have : (mdegree E s' w : ℝ) * nk / D - nk = ((mdegree E s' w : ℝ) - D) * nk / D := by
        field_simp
      rw [this, abs_div, abs_mul, abs_of_nonneg hnk0, abs_of_pos hDpos, div_le_iff₀ hDpos]
      have := mul_le_mul_of_nonneg_right (hdeg w) hnk0
      linarith
    have h3 : 2 * β ≤ Real.sqrt β := by
      have he : 2 * β = 2 * Real.sqrt β * Real.sqrt β := by rw [mul_assoc, hββ]
      rw [he]
      exact mul_le_of_le_one_left hsβ0 (by linarith)
    calc |((s'.filter fun y => w ∈ E y ∧ part y = k).card : ℝ) - nk|
        ≤ |((s'.filter fun y => w ∈ E y ∧ part y = k).card : ℝ) - mdegree E s' w * nk / D| +
          |(mdegree E s' w : ℝ) * nk / D - nk| := abs_sub_le _ _ _
      _ ≤ β * nk + β * nk := add_le_add h1.le h2
      _ ≤ Real.sqrt β * nk := by nlinarith
  -- processing the blocks
  have hinv : ∀ j ≤ K, ∃ N, ColouringInv E s s' R (nearFullVerts E s ε) S M part blk γ ε j N := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨M, colouringInv_zero hM hMR⟩
    | succ j ih =>
      intro hj
      obtain ⟨N, hN⟩ := ih (by omega)
      exact colouring_step hV h81n h76n h77n hρ hε hγ hξ hκγ hβγ hβ4 hDn hFVn E s s' hlin hs'
        𝒱 R hRG hU𝒱 huniv hRabs hs'R S hSU hSc M hM hMR hMc hMe part blk hpart hnk
        (by omega) hN
  obtain ⟨N, hN⟩ := hinv K le_rfl
  have hfin := colouringInv_final hN
  rw [hV] at hfin
  exact ⟨N, hfin⟩

/-- For $n \ge 9$, $2n + 3 \le n^{\log n}$. -/
private theorem two_mul_add_three_le_rpow_log {n : ℝ}
    (hn : 9 ≤ n) : 2 * n + 3 ≤ n ^ Real.log n := by
  have hn0 : 0 < n := by linarith
  have hlog : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  calc 2 * n + 3 ≤ n ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    _ ≤ n ^ Real.log n := Real.rpow_le_rpow_of_exponent_le (by linarith) hlog

/-- **Main colouring lemma (Lemma 8.2), from Lemmas 8.1, 7.6 and 7.7.** Assume Lemma 8.1 (in the
form: for $\kappa, \gamma$ small, then $r$ large and $\beta$ small, then $n$ large, and $n^{1/2} \le
D \le n$, the matchings $M_1, \dots, M_D$ extend by edges of $s'$ to $(\gamma, \kappa)$-pseudorandom
matchings covering all but $\gamma |F| + \kappa \max(|F|, D)$ edges of each $F \in \mathcal F_E$),
Lemma 7.6 (with $G$, $U$ as below, in the form: for $\rho, \varepsilon$ small, then $\gamma$, then
$\kappa$, then $\xi$ small and $n$ large, if $|U| \le n/100$ then pairwise disjoint matchings $N_1,
\dots, N_k$, $k \le \kappa n$, of a linear multi-hypergraph on $n$ vertices, each with $(H, N_i, R,
\emptyset)$ absorbable by pseudorandomness, extend by edges in $R \subseteq E(G)$ to matchings with
perfect coverage of $U$) and Lemma 7.7 (in the form: under the same quantifiers, if $|U| \ge n/100$
and $S \subseteq U$ has $|S| \ge \gamma n$ when $|U| > (1 - 2\varepsilon) n$, such matchings with
each $(H, N_i, R, S)$ absorbable by pseudorandomness extend by edges in $R$ to matchings with
perfect coverage of $U$ if $|U| \le (1 - 2\varepsilon) n$ and nearly-perfect coverage with defects
in $S$ otherwise). Then Lemma 8.2 holds in the following form.

There are $\varepsilon_0, \rho_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$
and $\rho \in (0, \rho_0)$ there is $\gamma_0 > 0$ such that for all $\gamma \in (0, \gamma_0)$
there are $r_0$, $\xi_0 > 0$ and $\beta_0 > 0$ such that for all integers $r \ge r_0$ and all
$\xi \in (0, \xi_0)$, $\beta \in (0, \beta_0)$ there is $n_0$ such that for all $n \ge n_0$ and
every integer $D$ with $n^{2/3} \le D \le n$ the following holds.
Let $H = (E_i)_{i \in s}$ be a linear multi-hypergraph on a set $V$ of $n$ vertices: a family
of subsets of $V$ indexed by a finite set $s$ with $|E_i \cap E_j| \le 1$ for distinct
$i, j \in s$. Write $G$ for the graph of the two-vertex edges of $H$, $U$ for the set of vertices
of degree at least $(1 - \varepsilon) n$ in $G$, $d_{s'}(w)$ for the number of $i \in s'$ with
$w \in E_i$, and $V(M) = \bigcup_{j \in M} E_j$ for a set $M$ of indices. Matchings are sets of
indices whose edges are pairwise disjoint, and an edge $E_j$ is in $R$ when its vertex set is an
edge of the graph $R$. Suppose that

* (C1) $S \subseteq U$, with $|S| \ge D + \gamma n$ if $|U| > (1 - 2\varepsilon) n$;
* (C2) $R \subseteq E(G)$ is a $(\rho, \gamma, \xi, \varepsilon)$-absorber (Definition 7.2 of the
  paper) for some family $\mathcal V$ of vertex sets with $U, V \in \mathcal V$;
* (C3) $s' \subseteq s$, and for $i \in s'$ the edge $E_i$ is not in $R$ and has at most $r$
  vertices; $|d_{s'}(w) - D| \le \beta D$ for every $w \in V$;
* (C4) $M_1, \dots, M_D \subseteq s \setminus s'$ are pairwise disjoint matchings with no edge in
  $R$ and $|V(M_i)| \le \beta D$, such that every $E_e$, $e \in s'$, meets $V(M_i)$ for at most
  $\beta D$ indices $i$.

Then there are pairwise disjoint matchings $N_1, \dots, N_D \subseteq s$ such that

* (8.2.1) $M_i \subseteq N_i$, and every $j \in N_i \setminus M_i$ lies in $s'$ or has $E_j$ in
  $R$;
* (8.2.2) for every vertex $w$, at most $\gamma D$ indices $j \in \bigcup_k N_k$ have $E_j$ in
  $R$ and $w \in E_j$, and at most $\gamma D$ indices $j \in s' \setminus \bigcup_k N_k$ have
  $w \in E_j$;
* (8.2.3) if $|U| \le (1 - 2\varepsilon) n$, every $N_i$ covers $U$ (perfect coverage);
  otherwise every vertex of $U$ is missed by at most one $N_i$, and every $N_i$ misses at most
  one vertex of $U$, which lies in $S$ (nearly-perfect coverage with defects in $S$).

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 8.2. -/
theorem lemma_8_2_of_lemma_8_1 (h81 : Lemma81Statement) (h76 : Lemma76Statement)
    (h77 : Lemma77Statement) : Lemma82Statement := by
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < c := fun c hc =>
    (eventually_mem_nhdsWithin.mono fun x hx => Set.mem_Ioi.1 hx).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc))
  have hswap : Tendsto (fun p : ℝ × ℝ => (p.2, p.1)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_snd.prodMk tendsto_fst
  obtain ⟨A, hA, hAP⟩ := h81.exists_mem
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := mem_prod_iff.1 hA
  have ht1' : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ t1 := ht1
  have ht2' : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ t2 := ht2
  filter_upwards [hswap.eventually h76, hswap.eventually h77,
    (small (1 / 100) (by norm_num)).prod_inl _, (small 1 one_pos).prod_inr _]
    with ερ h76a h77a hε hρ
  obtain ⟨ε, ρ⟩ := ερ
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hρ0, hρ1⟩ := hρ
  dsimp only at h76a h77a hε0 hε1 hρ0 hρ1 ⊢
  have hdiv4 : Tendsto (fun x : ℝ => x / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    · have h0 : Tendsto (fun x : ℝ => x / 4) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).div_const (4 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    · exact Set.mem_Ioi.2 (div_pos (Set.mem_Ioi.1 hx) (by norm_num))
  filter_upwards [hdiv4.eventually h76a, hdiv4.eventually h77a, hdiv4.eventually ht2',
    small 1 one_pos] with γ h76b h77b hγt2 hγ
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨κ, h76c, h77c, hκt1, hκ⟩ :=
    (h76b.and (h77b.and (ht1'.and (small (γ / 16) (by linarith))))).exists
  obtain ⟨hκ0, hκγ⟩ := hκ
  have h81a := hAP (κ, γ / 4) (ht12 ⟨hκt1, hγt2⟩)
  dsimp only at h81a
  set K := ⌈2 / κ⌉₊ with hK
  have hK0 : 0 < K := Nat.ceil_pos.2 (by positivity)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hKκ : 2 / κ ≤ (K : ℝ) := Nat.le_ceil _
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx =>
      Real.sqrt_pos.2 hx⟩
    have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun p : ℕ × ℝ × ℝ => (p.1, Real.sqrt p.2.2))
      (atTop ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (atTop ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_fst.prodMk (hsqrt.comp (tendsto_snd.comp tendsto_snd))
  set m0 : ℝ := min (γ / 2) (1 / (4 * K)) with hm0
  have hm0pos : 0 < m0 := lt_min (by linarith) (by positivity)
  filter_upwards [hmap.eventually h81a, (h76c.prod_inl (𝓝[>] (0 : ℝ))).prod_inr atTop,
    (h77c.prod_inl (𝓝[>] (0 : ℝ))).prod_inr atTop,
    ((small (m0 ^ 2) (by positivity)).prod_inr (𝓝[>] (0 : ℝ))).prod_inr atTop,
    ((small 1 one_pos).prod_inl (𝓝[>] (0 : ℝ))).prod_inr atTop]
    with p h81b h76d h77d hβ hξ
  obtain ⟨r, ξ, β⟩ := p
  obtain ⟨hβ0, hβm⟩ := hβ
  obtain ⟨hξ0, hξ1⟩ := hξ
  dsimp only at h81b h76d h77d hβ0 hβm hξ0 hξ1 ⊢
  have hsβ : Real.sqrt β < m0 := by
    have := Real.sqrt_lt_sqrt hβ0.le hβm
    rwa [Real.sqrt_sq hm0pos.le] at this
  have hβγ : Real.sqrt β ≤ γ / 2 := hsβ.le.trans (min_le_left _ _)
  have hβ4K : Real.sqrt β ≤ 1 / (4 * K) := hsβ.le.trans (min_le_right _ _)
  have hβK : Real.sqrt β ≤ 1 / (2 * K) :=
    hβ4K.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hβ4 : Real.sqrt β ≤ 1 / 4 :=
    hβ4K.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Y0, hY0⟩ := eventually_atTop.1
    (eventually_rpow_le_mul (a := 3 / 4) (by norm_num) (c := 1 / (2 * K)) (by positivity))
  filter_upwards [h81b, h76d, h77d, eventually_ge_atTop 9,
    hpow.eventually_ge_atTop (max (4 * K) Y0),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / κ),
    eventually_mul_exp_neg_lt_one (c := β ^ 2 / (4 * K ^ 2)) (by positivity) (2 * K)]
    with n h81n h76n h77n hn9 hnY hnκ hnexp
  intro D hD1 hD2 V _ _ hV ι _ E s hlin S hSU hSc R 𝒱 hRG hU𝒱 huniv hRabs s' hs' hs'R hdeg
    M hM hMR hMc hMe
  have hn9r : (9 : ℝ) ≤ n := by exact_mod_cast hn9
  have hD4K : 4 * (K : ℝ) ≤ D := ((le_max_left _ _).trans hnY).trans hD1
  have hDsq : (n : ℝ) ^ (1 / 2 : ℝ) ≤ D / (2 * K) := by
    have hy : Y0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := (le_max_right _ _).trans hnY
    have h := hY0 _ hy
    have he : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [he] at h
    calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / (2 * K) * (n : ℝ) ^ (2 / 3 : ℝ) := h
      _ ≤ 1 / (2 * K) * D := mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = D / (2 * K) := by ring
  have hκn : 2 ≤ κ * n := by
    rw [div_le_iff₀ hκ0] at hnκ
    linarith
  have hexp : 2 * n * K * Real.exp (-(β ^ 2 * (D / (2 * K)) ^ 2 / D)) < 1 := by
    have hDpos : (0 : ℝ) < D := by linarith
    have he : β ^ 2 * (D / (2 * K)) ^ 2 / D = β ^ 2 / (4 * K ^ 2) * D := by
      field_simp
      ring
    have h1 : Real.exp (-(β ^ 2 * (D / (2 * K)) ^ 2 / D)) ≤
        Real.exp (-(β ^ 2 / (4 * K ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ))) := by
      rw [he]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hD1 (by positivity : (0 : ℝ) ≤ β ^ 2 / (4 * K ^ 2))
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * n * K)
    have h3 : 2 * K * n * Real.exp (-(β ^ 2 / (4 * K ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ))) =
        2 * n * K * Real.exp (-(β ^ 2 / (4 * K ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ))) := by ring
    linarith
  exact colouring_core h81n h76n h77n ⟨hρ0, hρ1⟩ ⟨hε0, by linarith⟩ ⟨hγ0, hγ1⟩ ⟨hξ0, hξ1⟩
    hκ0 hκγ.le hβ0 hβγ hβ4 hK0 hKκ hβK hD4K hD2 hDsq hκn (two_mul_add_three_le_rpow_log hn9r)
    hexp hV E s hlin S hSU hSc R 𝒱 hRG hU𝒱 huniv hRabs s' hs' hs'R hdeg M hM hMR hMc hMe

/-- **Main colouring lemma (Lemma 8.2), from Corollary 4.3 and Lemmas 7.6 and 7.7.** Assume
Corollary 4.3 (in the form: for $r \ge 2$, $\kappa, \gamma \in (0, 1)$ and all sufficiently large
$n$, every $r$-uniform linear hypergraph on $n$ vertices with all degrees within $\kappa D$ of a
real $D \ge n^{1/100}$, and every family $\mathcal F$ of vertex sets with $|\mathcal F| \le n^{2
\log n}$, admit a matching $M$ with $\bigl||S \setminus V(M)| - \gamma |S|\bigr| \le 4\kappa |S|$
for all $S \in \mathcal F$ with $|S| \ge D^{1/20}$), Lemma 7.6 (with $G$, $U$ as below, in the form:
for $\rho, \varepsilon$ small, then $\gamma$, then $\kappa$, then $\xi$ small and $n$ large, if $|U|
\le n/100$ then pairwise disjoint matchings $N_1, \dots, N_k$, $k \le \kappa n$, of a linear
multi-hypergraph on $n$ vertices, each with $(H, N_i, R, \emptyset)$ absorbable by pseudorandomness,
extend by edges in $R \subseteq E(G)$ to matchings with perfect coverage of $U$) and Lemma 7.7 (in
the form: under the same quantifiers, if $|U| \ge n/100$ and $S \subseteq U$ has $|S| \ge \gamma n$
when $|U| > (1 - 2\varepsilon) n$, such matchings with each $(H, N_i, R, S)$ absorbable by
pseudorandomness extend by edges in $R$ to matchings with perfect coverage of $U$ if $|U| \le (1 -
2\varepsilon) n$ and nearly-perfect coverage with defects in $S$ otherwise). Then Lemma 8.2 holds in
the following form (Lemma 8.1 is derived from Corollary 4.3 on the page of the nibble lemma).

There are $\varepsilon_0, \rho_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$
and $\rho \in (0, \rho_0)$ there is $\gamma_0 > 0$ such that for all $\gamma \in (0, \gamma_0)$
there are $r_0$, $\xi_0 > 0$ and $\beta_0 > 0$ such that for all integers $r \ge r_0$ and all
$\xi \in (0, \xi_0)$, $\beta \in (0, \beta_0)$ there is $n_0$ such that for all $n \ge n_0$ and
every integer $D$ with $n^{2/3} \le D \le n$ the following holds.
Let $H = (E_i)_{i \in s}$ be a linear multi-hypergraph on a set $V$ of $n$ vertices: a family
of subsets of $V$ indexed by a finite set $s$ with $|E_i \cap E_j| \le 1$ for distinct
$i, j \in s$. Write $G$ for the graph of the two-vertex edges of $H$, $U$ for the set of vertices
of degree at least $(1 - \varepsilon) n$ in $G$, $d_{s'}(w)$ for the number of $i \in s'$ with
$w \in E_i$, and $V(M) = \bigcup_{j \in M} E_j$ for a set $M$ of indices. Matchings are sets of
indices whose edges are pairwise disjoint, and an edge $E_j$ is in $R$ when its vertex set is an
edge of the graph $R$. Suppose that

* (C1) $S \subseteq U$, with $|S| \ge D + \gamma n$ if $|U| > (1 - 2\varepsilon) n$;
* (C2) $R \subseteq E(G)$ is a $(\rho, \gamma, \xi, \varepsilon)$-absorber (Definition 7.2 of the
  paper) for some family $\mathcal V$ of vertex sets with $U, V \in \mathcal V$;
* (C3) $s' \subseteq s$, and for $i \in s'$ the edge $E_i$ is not in $R$ and has at most $r$
  vertices; $|d_{s'}(w) - D| \le \beta D$ for every $w \in V$;
* (C4) $M_1, \dots, M_D \subseteq s \setminus s'$ are pairwise disjoint matchings with no edge in
  $R$ and $|V(M_i)| \le \beta D$, such that every $E_e$, $e \in s'$, meets $V(M_i)$ for at most
  $\beta D$ indices $i$.

Then there are pairwise disjoint matchings $N_1, \dots, N_D \subseteq s$ such that

* (8.2.1) $M_i \subseteq N_i$, and every $j \in N_i \setminus M_i$ lies in $s'$ or has $E_j$ in
  $R$;
* (8.2.2) for every vertex $w$, at most $\gamma D$ indices $j \in \bigcup_k N_k$ have $E_j$ in
  $R$ and $w \in E_j$, and at most $\gamma D$ indices $j \in s' \setminus \bigcup_k N_k$ have
  $w \in E_j$;
* (8.2.3) if $|U| \le (1 - 2\varepsilon) n$, every $N_i$ covers $U$ (perfect coverage);
  otherwise every vertex of $U$ is missed by at most one $N_i$, and every $N_i$ misses at most
  one vertex of $U$, which lies in $S$ (nearly-perfect coverage with defects in $S$).

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 8.2. -/
theorem lemma_8_2 (h43 : Cor43Statement) (h76 : Lemma76Statement) (h77 : Lemma77Statement) :
    Lemma82Statement :=
  lemma_8_2_of_lemma_8_1 (lemma_8_1 h43) h76 h77

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
