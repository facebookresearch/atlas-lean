/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.ReadDepthMultiplicity
public meta import CSLibExt.Bioinformatics.Assembly.ReadDepthMultiplicity

/-!
# Read-depth multiplicity tests

Executed fixtures for `contigDepth` on a circular genome of length `6` with reads of length `2`
starting at `0`, `1` and `3` (base depths `1, 2, 1, 1, 1, 0`), and a read starting at `5` that
wraps past the end of the genome to cover base `0`. An exhaustive check of the expectation identity
over all `4 ^ 3 = 64` start tuples of `N = 3` reads of length `L = 2` on `G = 4`, for a contig
collapsing `k = 2` copies: the contig depths total `k * N * L * G ^ (N - 1) = 192`. Outside the
hypothesis `L ≤ G` the identity fails. `medianContigDepth` is evaluated on contigs of odd and even
length. A non-vacuity witness for the hypotheses of the limit clause: with `L = G = 2` every read
covers every base, so the median depth of a two-copy contig is exactly `2 N = 2 D`, and the
estimate `D̂ = N` is exact.
-/

namespace Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity

open Filter Topology LanderWaterman

-- Base depths for reads of length `2` starting at `0`, `1`, `3` on `Fin 6`.
#guard (List.finRange 6).map (fun x => depth 2 (![0, 1, 3] : Fin 3 → Fin 6) x) = [1, 2, 1, 1, 1, 0]
-- A read starting at `5` wraps around and covers bases `5` and `0`.
#guard depth 2 (![5] : Fin 1 → Fin 6) 0 = 1
-- Collapsing copies at positions `0` and `1` adds their depths `1 + 2`.
#guard contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![0, 1] = 3
#guard contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![1, 5] = 2
-- Coincident positions are counted once per copy.
#guard contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![1, 1] = 4

-- Exhaustive expectation identity: `G = 4`, `N = 3`, `L = 2`, two copies.
#guard (∑ s : Fin 3 → Fin 4, contigDepth 2 s ![0, 2]) = 2 * 3 * 2 * 4 ^ 2
#guard (∑ s : Fin 3 → Fin 4, contigDepth 2 s ![1, 1]) = 2 * 3 * 2 * 4 ^ 2
-- Outside `L ≤ G` every read covers every base: the total is `k * N * G ^ N = 18`, not
-- `k * N * L * G ^ (N - 1) = 42`.
#guard (∑ s : Fin 2 → Fin 3, contigDepth 7 s ![0]) = 18

/-- The expectation clause, instantiated: two copies, `G = 4`, `N = 3`, `L = 2`. -/
example :
    (∑ s : Fin 3 → Fin 4, (contigDepth 2 s ![0, 2] : ℝ)) / (4 : ℝ) ^ 3 = 2 * (3 * 2 / 4) := by
  have h := (round_medianContigDepth_div_eq_multiplicity (k := 2) (by norm_num) (fun _ => 4)
    (fun _ => 3) (fun _ => 2) (fun _ => 1) (fun _ => by norm_num) (fun _ => one_pos)
    (fun _ _ => ![0, 2]) (fun _ => (3 : ℝ) * 2 / 4) (fun _ => by norm_num)
    (fun _ _ => 0)).1 0 0
  simpa using h

/-- Odd length: depths `1, 2, 0` have median `1`. -/
example : medianContigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![![0], ![1], ![5]] = 1 := by
  have h0 : contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![0] = 1 := by decide
  have h1 : contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![1] = 2 := by decide
  have h2 : contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![5] = 0 := by decide
  simp [medianContigDepth, List.ofFn_succ, h0, h1, h2, List.insertionSort_nil]

/-- Even length: depths `3, 2` (two copies each) have median `5 / 2`. -/
example : medianContigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![![0, 1], ![1, 5]] = 5 / 2 := by
  have h0 : contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![0, 1] = 3 := by decide
  have h1 : contigDepth 2 (![0, 1, 3] : Fin 3 → Fin 6) ![1, 5] = 2 := by decide
  simp [medianContigDepth, List.ofFn_succ, h0, h1, List.insertionSort_nil]
  norm_num

-- With reads as long as the genome, every read covers every base.
private lemma depth_self {N : ℕ} (starts : Fin N → Fin 2) (x : Fin 2) : depth 2 starts x = N := by
  have h : (Finset.univ.filter fun j => Covers 2 2 (starts j) x) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => Nat.mod_lt _ two_pos
  simp [depth, h]

-- So a contig of one base collapsing the two positions has median depth `2 N`.
private lemma medianContigDepth_self {N : ℕ} (starts : Fin N → Fin 2) :
    medianContigDepth 2 starts (fun (_ : Fin 1) (c : Fin 2) => c) = 2 * N := by
  simp [medianContigDepth, contigDepth, depth_self, List.insertionSort_nil]

/-- Non-vacuity of the limit clause's hypotheses (a degenerate witness with exact depths):
`G = L = 2`, `N n = n`, a one-base contig collapsing `k = 2` copies, and the estimate
`D̂ = n = D`. -/
example : Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts : Fin n → Fin 2 =>
    round (medianContigDepth 2 starts (fun (_ : Fin 1) (c : Fin 2) => c) / (n : ℝ)) = 2))
    atTop (𝓝 1) := by
  refine (round_medianContigDepth_div_eq_multiplicity (k := 2) (by norm_num) (fun _ => 2)
    (fun n => n) (fun _ => 2) (fun _ => 1) (fun _ => le_rfl) (fun _ => one_pos)
    (fun _ _ c => c) (fun n => (n : ℝ) * 2 / 2) (fun _ => by norm_num)
    (fun n _ => (n : ℝ))).2 ?_ ?_
  · intro ε hε
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [normalizedCount, div_self hn', not_le.mpr hε]
  · intro ε hε
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [normalizedCount, medianContigDepth_self, mul_div_cancel_right₀ _ hn', not_le.mpr hε]

end Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity
