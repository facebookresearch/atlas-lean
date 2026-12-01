/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.LanderWaterman

/-!
# Read-depth multiplicity of assembly-graph contigs

Unicycler (Wick, Judd, Gorrie and Holt, 2017, "Multiplicity") estimates how many genomic copies a
contig of the assembly graph collapses from its read depth: a contig whose sequence occurs `k` times
in the genome attracts the reads of all `k` copies, so its median read depth `d` is close to `k D`,
where `D` is the depth of single-copy sequence, and `round (d / D̂)` estimates `k` from an estimate
`D̂` of `D`.

This file states this in the Lander–Waterman model of `LanderWaterman`: `N` reads of length
`L ≤ G` whose start positions are independent and uniform on a circular genome `Fin G` (all `G ^ N`
start tuples equally likely, `normalizedCount`), at expected depth `N L / G` at every base. A contig
of `ℓ` bases collapses `k` copies: base `i` of copy `c` lies at genome position `pos i c`, and the
read depth of base `i` of the contig is the sum of the depths (`depth`) of its `k` genome positions
(`contigDepth`). Its median read depth along the contig is `medianContigDepth`.

## Main results

* `round_medianContigDepth_div_eq_multiplicity`: along any sequence of such experiments,
  1. the expected read depth of every base of the contig is `k D`, with `D = N L / G`;
  2. if an estimate `D̂` of `D` satisfies `D̂ / D → 1`, and the median read depth `d` satisfies
     `d / D - k → 0`, both in probability, then `round (d / D̂) = k` with probability tending
     to `1`.

## Not covered

Genomes of several replicons, linear genomes (whose bases near either end have smaller expected
depth), replicons present in several copies per cell, the median depth over the whole assembly as
the estimate `D̂`, and Unicycler's propagation of multiplicities along graph connections.

## References

* R. R. Wick, L. M. Judd, C. L. Gorrie and K. E. Holt, *Unicycler: Resolving bacterial genome
  assemblies from short and long sequencing reads*, PLoS Comput. Biol. 13 (2017), e1005595,
  Design and implementation, "Multiplicity".
* E. S. Lander and M. S. Waterman, *Genomic mapping by fingerprinting random clones: a
  mathematical analysis*, Genomics 2 (1988), 231–239.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity

open Filter Topology LanderWaterman

/-- The read depth of a base of a contig that collapses `k` copies of its sequence: the base lies at
genome position `p c` in copy `c`, every read covering any of these positions maps to the contig,
and the depths (`depth`) of the `k` positions add up (a read covering several of them counts once
for each). -/
def contigDepth {G N k : ℕ} (L : ℕ) (starts : Fin N → Fin G) (p : Fin k → Fin G) : ℕ :=
  ∑ c, depth L starts (p c)

/-- The median read depth along a contig of `ℓ` bases, where base `i` lies at genome positions
`pos i : Fin k → Fin G` in the `k` copies: with the `ℓ` read depths `contigDepth L starts (pos i)`
sorted increasingly, the middle one for odd `ℓ`, and the mean of the two middle ones for even
`ℓ ≥ 2` (`0` for `ℓ = 0`). -/
noncomputable def medianContigDepth {G N k ℓ : ℕ} (L : ℕ) (starts : Fin N → Fin G)
    (pos : Fin ℓ → Fin k → Fin G) : ℝ :=
  let sorted := (List.ofFn fun i => contigDepth L starts (pos i)).insertionSort (· ≤ ·)
  ((sorted.getD ((ℓ - 1) / 2) 0 : ℝ) + sorted.getD (ℓ / 2) 0) / 2

private lemma offset_eq' {G : ℕ} (a b : Fin G) :
    (a.val + G - b.val) % G = (a - b).val := by
  rw [Fin.val_sub]
  have hb := b.isLt
  have he : a.val + G - b.val = G - b.val + a.val := by omega
  rw [he]

/- For `L ≤ G`, exactly `L` start positions cover a given base. -/
private lemma card_covering' {G L : ℕ} (hL : L ≤ G) (x : Fin G) :
    (Finset.univ.filter fun s => Covers G L s x).card = L := by
  classical
  let : NeZero G := ⟨by have := x.isLt; omega⟩
  calc
    _ = (Finset.univ.filter fun d : Fin G => d.val < L).card := by
      refine Finset.card_bij (fun s _ => x - s) ?_ ?_ ?_
      · intro s hs
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Covers, offset_eq'] using hs
      · intro s _ t _ h
        exact sub_right_injective h
      · intro d hd
        refine ⟨x - d, ?_, by simp⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Covers, offset_eq',
          sub_sub_cancel] using hd
    _ = L := by simpa [Nat.min_eq_right hL] using (Fin.card_filter_val_lt (n := G) (m := L))

/- For `L ≤ G`, read `j` covers a given base in exactly `L * G ^ (N - 1)` start tuples. -/
private lemma card_covers_read {G L N : ℕ} (hL : L ≤ G) (j : Fin N) (x : Fin G) :
    (Finset.univ.filter fun starts : Fin N → Fin G => Covers G L (starts j) x).card =
      L * G ^ (N - 1) := by
  classical
  have he : (Finset.univ.filter fun starts : Fin N → Fin G => Covers G L (starts j) x) =
      Fintype.piFinset (fun i : Fin N =>
        if i = j then Finset.univ.filter (fun s => Covers G L s x) else Finset.univ) := by
    ext starts
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi
        simpa using h
      · simp [hi]
    · intro h
      simpa using h j
  rw [he, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, card_covering' hL x, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite]
  simp [Finset.filter_eq', Finset.filter_ne']

/- For `L ≤ G`, the depths of a base summed over all `G ^ N` start tuples total
`N * (L * G ^ (N - 1))`. -/
private lemma sum_depth {G L N : ℕ} (hL : L ≤ G) (x : Fin G) :
    ∑ starts : Fin N → Fin G, depth L starts x = N * (L * G ^ (N - 1)) := by
  classical
  simp only [depth, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, card_covers_read hL _ x]
  simp

/- **Expected read depth of a collapsed contig base**: for `L ≤ G`, the read depth of a base
whose `k` copies lie at positions `p`, averaged over the `G ^ N` start tuples, is
`k * (N L / G)`. -/
private lemma average_contigDepth {G N k L : ℕ} (hL : L ≤ G) (p : Fin k → Fin G) :
    (∑ starts : Fin N → Fin G, (contigDepth L starts p : ℝ)) / (G : ℝ) ^ N =
      k * ((N : ℝ) * L / G) := by
  have hsum : ∑ starts : Fin N → Fin G, contigDepth L starts p = k * (N * (L * G ^ (N - 1))) := by
    simp only [contigDepth]
    rw [Finset.sum_comm]
    simp [sum_depth hL]
  rw [← Nat.cast_sum, hsum]
  rcases Nat.eq_zero_or_pos G with hG | hG
  · subst hG
    have hL0 : L = 0 := by omega
    subst hL0
    simp
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have hG' : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 1 m]
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [pow_succ]
  field_simp

/- On a nonempty genome, an event and its complement have normalized counts adding to `1`. -/
private lemma normalizedCount_filter_not {G N : ℕ} (hG : 0 < G)
    (q : (Fin N → Fin G) → Prop) [DecidablePred q] :
    normalizedCount (Finset.univ.filter fun s => ¬ q s) =
      1 - normalizedCount (Finset.univ.filter q) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) q
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  have hpow : (G : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hG.ne')
  simp only [normalizedCount]
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpow]
  exact_mod_cast (by omega : _ = G ^ N)

/- Normalized counts are monotone and subadditive: an event contained in the union of two
events has normalized count at most the sum of theirs. -/
private lemma normalizedCount_le_add {G N : ℕ} {E A B : Finset (Fin N → Fin G)}
    (h : E ⊆ A ∪ B) :
    normalizedCount E ≤ normalizedCount A + normalizedCount B := by
  simp only [normalizedCount, ← add_div]
  gcongr
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le A B)

/- The deterministic core: if `|e / D - 1| < 1 / (4 (k + 1))` and `|d / D - k| < 1 / 4`, then
`|d / e - k| < 1 / 2`, so `round (d / e) = k`. -/
private lemma round_div_eq {k : ℕ} {d e D : ℝ} (he : |e / D - 1| < 1 / (4 * (k + 1)))
    (hd : |d / D - k| < 1 / 4) : round (d / e) = k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hη : 1 / (4 * ((k : ℝ) + 1)) ≤ 1 / 4 := by
    gcongr
    linarith
  set u := d / D with hu
  set v := e / D with hv
  have hv' : 3 / 4 < v := by
    have := (abs_lt.mp he).1
    linarith
  have hD : D ≠ 0 := by
    rintro rfl
    simp [hv] at hv'
    linarith
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [hv] at hv'
    linarith
  have hde : d / e = u / v := by
    rw [hu, hv]
    field_simp
  rw [hde, round_eq_iff, Set.mem_Ico, Int.cast_natCast]
  have hvpos : 0 < v := by linarith
  have h1 := abs_lt.mp hd
  have h2 := abs_lt.mp he
  -- `|u - k v| < 1 / 4 + k / (4 (k + 1)) ≤ (1 / 2) v`
  have hkv : |u - k * v| < 1 / 2 * v := by
    have hk1 : (0 : ℝ) < 4 * (k + 1) := by positivity
    have hbound : |k * (1 - v)| ≤ k * (1 / (4 * (k + 1))) := by
      rw [abs_mul, abs_of_nonneg hk]
      gcongr
      rw [abs_sub_comm]
      exact (abs_lt.mpr h2).le
    have htri : |u - k * v| ≤ |u - k| + |k * (1 - v)| := by
      have : u - k * v = (u - k) + k * (1 - v) := by ring
      rw [this]
      exact abs_add_le _ _
    have hkey : (1 : ℝ) / 4 + k * (1 / (4 * (k + 1))) < 1 / 2 * (1 - 1 / (4 * (k + 1))) := by
      field_simp
      nlinarith
    have hv2 : (1 : ℝ) / 2 * (1 - 1 / (4 * (k + 1))) < 1 / 2 * v := by linarith
    calc |u - k * v| ≤ |u - k| + |k * (1 - v)| := htri
      _ < 1 / 4 + k * (1 / (4 * (k + 1))) := by
        have := abs_lt.mpr h1
        linarith
      _ < 1 / 2 * v := hkey.trans hv2
  have hkv' := abs_lt.mp hkv
  constructor
  · rw [le_div_iff₀ hvpos]
    nlinarith [hkv'.1]
  · rw [div_lt_iff₀ hvpos]
    nlinarith [hkv'.2]

/- The probabilistic step, for any statistics `d n`, `e n` of the read starts of experiment `n`
and any constants `D n`: if `e / D → 1` and `d / D - k → 0` in probability, then
`round (d / e) = k` with probability tending to `1`. -/
private lemma tendsto_normalizedCount_round_div_eq {G N : ℕ → ℕ} (hG : ∀ n, 0 < G n) (k : ℕ)
    (D : ℕ → ℝ) (d e : ∀ n, (Fin (N n) → Fin (G n)) → ℝ)
    (he : ∀ ε > 0, Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
      ε ≤ |e n starts / D n - 1|)) atTop (𝓝 0))
    (hd : ∀ ε > 0, Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
      ε ≤ |d n starts / D n - k|)) atTop (𝓝 0)) :
    Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
      round (d n starts / e n starts) = k)) atTop (𝓝 1) := by
  classical
  have hη : (0 : ℝ) < 1 / (4 * (k + 1)) := by positivity
  have hsum := (he _ hη).add (hd (1 / 4) (by norm_num))
  rw [add_zero] at hsum
  -- the failure probability is squeezed between `0` and the two deviation probabilities
  have hfail : Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
      ¬ round (d n starts / e n starts) = k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hsum
    · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    · apply normalizedCount_le_add
      intro starts hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hs ⊢
      by_contra hc
      simp only [not_or, not_le] at hc
      exact hs (round_div_eq hc.1 hc.2)
  have h1 : Tendsto (fun n => 1 - normalizedCount (Finset.univ.filter fun starts =>
      ¬ round (d n starts / e n starts) = k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  refine h1.congr fun n => ?_
  rw [← normalizedCount_filter_not (hG n)]
  simp only [not_not]

/-- **Read-depth multiplicity of a collapsed contig** (Wick, Judd, Gorrie and Holt, 2017,
"Multiplicity"). Consider a sequence of sequencing experiments `n`. Experiment `n` places `N n`
reads of length `L n ≤ G n` at independent uniform start positions on a circular genome of length
`G n` (all start tuples equally likely, `normalizedCount`), at expected per-base depth
`D n = N n * L n / G n`. A contig of `ℓ n ≥ 1` bases collapses `k ≥ 1` copies of its sequence:
base `i` of copy `c` lies at genome position `pos n i c` (any positions), and the read depth of
base `i` of the contig sums the depths of its `k` positions (`contigDepth`). Then:

1. for every `n` and every base `i`, the expected read depth of base `i` of the contig (its average
   over the `G n ^ N n` start tuples) is `k * D n`;
2. let `d n` be the median read depth along the contig (`medianContigDepth`) and `Dhat n` any
   statistic of the read starts: if, for every `ε > 0`, the probabilities that
   `|Dhat n / D n - 1| ≥ ε` and that `|d n / D n - k| ≥ ε` tend to `0` (convergence in probability
   of `Dhat / D` to `1` and of `d / D - k` to `0`), then the probability that
   `round (d n / Dhat n) = k` tends to `1`.

Here `round x = ⌊x + 1 / 2⌋` (half-integers round up) and `x / 0 = 0`. -/
theorem round_medianContigDepth_div_eq_multiplicity {k : ℕ} (hk : 0 < k) (G N L ℓ : ℕ → ℕ)
    (hL : ∀ n, L n ≤ G n) (hℓ : ∀ n, 0 < ℓ n) (pos : ∀ n, Fin (ℓ n) → Fin k → Fin (G n))
    (D : ℕ → ℝ) (hD : ∀ n, D n = (N n : ℝ) * L n / G n)
    (Dhat : ∀ n, (Fin (N n) → Fin (G n)) → ℝ) :
    (∀ n (i : Fin (ℓ n)), (∑ starts : Fin (N n) → Fin (G n),
        (contigDepth (L n) starts (pos n i) : ℝ)) / (G n : ℝ) ^ N n = k * D n) ∧
      ((∀ ε > 0, Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
          ε ≤ |Dhat n starts / D n - 1|)) atTop (𝓝 0)) →
        (∀ ε > 0, Tendsto (fun n => normalizedCount (Finset.univ.filter
          fun starts : Fin (N n) → Fin (G n) =>
            ε ≤ |medianContigDepth (L n) starts (pos n) / D n - k|)) atTop (𝓝 0)) →
        Tendsto (fun n => normalizedCount (Finset.univ.filter fun starts =>
          round (medianContigDepth (L n) starts (pos n) / Dhat n starts) = k)) atTop (𝓝 1)) := by
  refine ⟨fun n i => ?_, fun hDhat hmed => ?_⟩
  · rw [hD n]
    exact average_contigDepth (hL n) (pos n i)
  · have hG : ∀ n, 0 < G n := fun n => Fin.pos (pos n ⟨0, hℓ n⟩ ⟨0, hk⟩)
    exact tendsto_normalizedCount_round_div_eq hG k D
      (fun n starts => medianContigDepth (L n) starts (pos n)) Dhat hDhat hmed

end Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity
