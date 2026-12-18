/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Nibble
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Absorption
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Random
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Random partitions with controlled degrees

A tool for the main colouring lemma (Lemma 8.2) of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku
and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023),
537–618: the edges of a multi-hypergraph $H'$ are distributed over blocks of colours so that
every vertex has, in every block, degree proportional to the size of the block.

## Main results

* `IsMatchingFam.card_filter_mem_le_one`: a matching has at most one edge at each vertex.
* `exists_degree_partition`: the random partition.
-/

@[expose] public section

open Filter Finset Topology

namespace MathlibExt.Combinatorics.LinearHypergraph

-- A matching has at most one edge containing a given vertex.
theorem IsMatchingFam.card_filter_mem_le_one {V ι : Type*} [DecidableEq V] {E : ι → Finset V}
    {N : Finset ι}
    (h : IsMatchingFam E N) (w : V) : (N.filter fun y => w ∈ E y).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  by_contra hab
  rw [mem_filter] at ha hb
  exact disjoint_left.1 (h ha.1 hb.1 hab) ha.2 hb.2

namespace ErdosFaberLovasz

open MathlibExt.Combinatorics.SimpleGraph.LocallySparse

-- Random partition with controlled degrees. Let $(E_j)_{j \in s'}$ be a multi-hypergraph on a
-- finite type $V$ with all degrees at most $2D$, let `blk : Fin D → Fin K` split $D$ colours into
-- blocks $I_k$ of at least $L > 0$ colours each, and let $\beta > 0$ with
-- $2|V| K e^{-\beta^2 L^2 / D} < 1$. Then there is a map `part` from edges to blocks such that
-- every vertex $w$ lies in $d(w)|I_k|/D \pm \beta |I_k|$ edges $j$ with `part j = k`, for every
-- block $k$. (Each edge picks a uniformly random colour and goes to its block; McDiarmid's
-- inequality and a union bound.)
theorem exists_degree_partition {V ι : Type} [Fintype V] [DecidableEq V]
    (E : ι → Finset V) (s' : Finset ι) {D K : ℕ} (hD : 0 < D) (blk : Fin D → Fin K)
    {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hblk : ∀ k, L ≤ ((univ.filter fun c => blk c = k).card : ℝ))
    (hdeg : ∀ w, (mdegree E s' w : ℝ) ≤ 2 * D)
    (hunion : 2 * Fintype.card V * K * Real.exp (-(β ^ 2 * L ^ 2 / D)) < 1) :
    ∃ part : ι → Fin K, ∀ w k,
      |((s'.filter fun j => w ∈ E j ∧ part j = k).card : ℝ) -
        mdegree E s' w * (univ.filter fun c => blk c = k).card / D| <
        β * (univ.filter fun c => blk c = k).card := by
  classical
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  set T : Fin K → Finset (Fin D) := fun k => univ.filter fun c => blk c = k with hT
  set cw : V → {j // j ∈ s'} → ℝ := fun w j => if w ∈ E j.1 then 1 else 0 with hcw
  have hcw0 : ∀ w j, 0 ≤ cw w j := fun w j => by
    simp only [hcw]
    split_ifs <;> norm_num
  have hcw1 : ∀ w j, cw w j ≤ 1 := fun w j => by
    simp only [hcw]
    split_ifs <;> norm_num
  have hsumcw : ∀ w, ∑ j, cw w j = mdegree E s' w := by
    intro w
    simp only [hcw]
    rw [Finset.sum_coe_sort s' (fun j => if w ∈ E j then (1 : ℝ) else 0), sum_boole]
    rfl
  set f : V → Fin K → ({j // j ∈ s'} → Fin D) → ℝ := fun w k x => wcount (cw w) (T k) x
    with hf
  have hmean : ∀ w k, uexp (f w k) = mdegree E s' w * (T k).card / D := by
    intro w k
    have h := uexp_wcount (cw w) (T k)
    rw [Fintype.card_fin, hsumcw] at h
    have h' : uexp (f w k) = (T k).card / D * mdegree E s' w := h
    rw [h']
    ring
  have hbad : ∀ w k, uprob (fun x => β * (T k).card ≤ |f w k x - uexp (f w k)|) ≤
      2 * Real.exp (-(β ^ 2 * L ^ 2 / D)) := by
    intro w k
    have htk : β * L ≤ β * (T k).card := mul_le_mul_of_nonneg_left (hblk k) hβ.le
    have htpos : 0 < β * (T k).card := lt_of_lt_of_le (by positivity) htk
    by_cases hS0 : ∑ j, cw w j ^ 2 = 0
    · have h0 : ∀ j, cw w j = 0 := by
        intro j
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (cw w j))).1 hS0 j
          (mem_univ _)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      have hf0 : ∀ x, f w k x = 0 := by
        intro x
        simp only [hf, wcount, h0, ite_self, sum_const_zero]
      have hm0 : uexp (f w k) = 0 := by
        have : f w k = fun _ => 0 := funext hf0
        rw [this]
        simp [uexp]
      have h00 : uprob (fun x => β * (T k).card ≤ |f w k x - uexp (f w k)|) = 0 := by
        unfold uprob
        rw [filter_false_of_mem fun x _ => by
          rw [hf0 x, hm0, sub_zero, abs_zero]
          exact not_le.2 htpos]
        simp
      rw [h00]
      positivity
    · have hSpos : 0 < ∑ j, cw w j ^ 2 :=
        lt_of_le_of_ne (sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hS0)
      have hSle : ∑ j, cw w j ^ 2 ≤ 2 * D := by
        have h1 := sum_sq_le_mul_sum (cw w) (hcw0 w) (hcw1 w)
        rw [one_mul, hsumcw] at h1
        exact h1.trans (hdeg w)
      have h1 := uprob_le_abs_sub_ge (f w k) (cw w) (hcw0 w)
        (fun j x y hxy => abs_wcount_sub_le (cw w) (hcw0 w) (T k) j x y hxy) htpos
      have h3 : -2 * (β * (T k).card) ^ 2 / ∑ j, cw w j ^ 2 ≤ -(β ^ 2 * L ^ 2 / D) := by
        rw [div_le_iff₀ hSpos]
        have h4 : β ^ 2 * L ^ 2 / D * ∑ j, cw w j ^ 2 ≤ β ^ 2 * L ^ 2 / D * (2 * D) :=
          mul_le_mul_of_nonneg_left hSle (by positivity)
        have h5 : β ^ 2 * L ^ 2 / D * (2 * D) = 2 * (β * L) ^ 2 := by
          field_simp
        have h6 : (β * L) ^ 2 ≤ (β * (T k).card) ^ 2 := pow_le_pow_left₀ (by positivity) htk 2
        nlinarith
      calc uprob (fun x => β * (T k).card ≤ |f w k x - uexp (f w k)|)
          ≤ 2 * Real.exp (-2 * (β * (T k).card) ^ 2 / ∑ j, cw w j ^ 2) := h1
        _ ≤ 2 * Real.exp (-(β ^ 2 * L ^ 2 / D)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (by norm_num)
  have hsum : ∑ p ∈ (univ : Finset (V × Fin K)),
      uprob (fun x => β * (T p.2).card ≤ |f p.1 p.2 x - uexp (f p.1 p.2)|) < 1 := by
    calc ∑ p ∈ (univ : Finset (V × Fin K)),
          uprob (fun x => β * (T p.2).card ≤ |f p.1 p.2 x - uexp (f p.1 p.2)|)
        ≤ ∑ _p ∈ (univ : Finset (V × Fin K)), 2 * Real.exp (-(β ^ 2 * L ^ 2 / D)) :=
          sum_le_sum fun p _ => hbad p.1 p.2
      _ = 2 * Fintype.card V * K * Real.exp (-(β ^ 2 * L ^ 2 / D)) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ < 1 := hunion
  obtain ⟨x, hx⟩ := exists_forall_not_of_sum_uprob_lt_one _ _ hsum
  refine ⟨fun j => if h : j ∈ s' then blk (x ⟨j, h⟩) else blk ⟨0, hD⟩, fun w k => ?_⟩
  have hgood := not_le.1 (hx (w, k) (mem_univ _))
  have hcount : ((s'.filter fun j => w ∈ E j ∧
      (if h : j ∈ s' then blk (x ⟨j, h⟩) else blk ⟨0, hD⟩) = k).card : ℝ) = f w k x := by
    simp only [hf, wcount, hcw, hT, mem_filter, mem_univ, true_and]
    rw [card_filter]
    push_cast
    rw [← Finset.sum_coe_sort s']
    refine sum_congr rfl fun j _ => ?_
    have hj : (if h : j.1 ∈ s' then blk (x ⟨j.1, h⟩) else blk ⟨0, hD⟩) = blk (x j) := by
      simp [j.2]
    rw [hj]
    by_cases h1 : w ∈ E j.1 <;> by_cases h2 : blk (x j) = k <;> simp [h1, h2]
  rw [hcount, ← hmean w k]
  exact hgood

end ErdosFaberLovasz

end MathlibExt.Combinatorics.LinearHypergraph
