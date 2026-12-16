/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Order.Field

/-!
# Minimum number of equal open cubes covering a closed rectangle

Strictly open faces matter when a side length is a positive integral multiple of the prescribed
cube side. A grid of separated points gives the lower bound even for cubes placed off the grid.
-/

public section

open Set Filter
open scoped Topology

namespace OpenCubeCoverCount

variable {ι : Type*} [Fintype ι]

private theorem cover_interval {a b s : ℝ} (hab : a ≤ b) (hs : 0 < s) :
    ∃ u : Fin (⌊(b - a) / s⌋₊ + 1) → ℝ, ∀ x ∈ Icc a b, ∃ j, x ∈ Ioo (u j) (u j + s) := by
  let n := ⌊(b - a) / s⌋₊ + 1
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hlen : b - a < n * s := (div_lt_iff₀ hs).mp
    (by simpa [n] using Nat.lt_floor_add_one ((b-a)/s))
  let d := ((b-a)/(n : ℝ) + s) / 2
  have hd : 0 < d := by dsimp [d]; positivity [sub_nonneg.mpr hab]
  have hstep : (b-a)/(n : ℝ) < s := (div_lt_iff₀ hn).mpr (by linarith)
  have hsmall : d < s := by dsimp [d]; linarith
  have hlarge : b-a < d * n := (div_lt_iff₀ hn).mp (by dsimp [d]; linarith)
  refine ⟨fun j => a + (j : ℕ) * d - (s-d)/2, fun x hx => ?_⟩
  let j := ⌊(x-a)/d⌋₊
  have h₀ : 0 ≤ (x-a)/d := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hj : j < n := (Nat.floor_lt h₀).mpr ((div_lt_iff₀ hd).mpr (by linarith [hx.2]))
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le h₀)
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x-a)/d))
  refine ⟨⟨j, hj⟩, ?_, ?_⟩ <;> dsimp [j] <;> linarith

/-- **Exact minimum number of fixed-side open cubes covering a closed rectangle.**
Let $[a,b]$ be a coordinate rectangle with finitely many sides $L_i=b_i-a_i\ge 0$. For
$s>0$, the least number of translates of the axis-aligned open cube of side $s$ covering the
rectangle is $\prod_i(\lfloor L_i/s\rfloor+1)$. Zero side lengths are allowed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.8, p. 115, poses a cover with nearly minimal total volume for a freely chosen side.
The fixed-side minimum and its lower bound for arbitrary placements are derived here. -/
theorem least_count {a b : ι → ℝ} (hab : a ≤ b) {s : ℝ} (hs : 0 < s) :
    IsLeast {k : ℕ | ∃ u : Fin k → ι → ℝ, ∀ x ∈ Icc a b, ∃ j, ∀ i, x i ∈ Ioo (u j i) (u j i + s)}
      (∏ i, (⌊(b i - a i) / s⌋₊ + 1)) := by
  classical
  let n := fun i => ⌊(b i - a i) / s⌋₊ + 1
  let G := (i : ι) → Fin (n i)
  have hcard : Fintype.card G = ∏ i, n i := by simp [G, Fintype.card_pi]
  constructor
  · choose u hu using fun i => cover_interval (hab i) hs
    let e := Fintype.equivFinOfCardEq hcard
    refine ⟨fun j i => u i (e.symm j i), fun x hx => ?_⟩
    choose v hv using fun i => hu i (x i) ⟨hx.1 i, hx.2 i⟩
    exact ⟨e v, fun i => by simpa using hv i⟩
  · rintro k ⟨u, hu⟩
    let g := fun (j : G) i => a i + (j i : ℕ) * s
    have hg (j : G) : g j ∈ Icc a b := by
      constructor <;> intro i
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le)
      · have h : (j i : ℕ) ≤ ⌊(b i - a i) / s⌋₊ := Nat.le_of_lt_succ (j i).isLt
        have hf := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hab i)) hs.le)
        have hj := (le_div_iff₀ hs).mp ((Nat.cast_le.mpr h).trans hf)
        dsimp [g]; linarith
    choose v hv using fun j => hu (g j) (hg j)
    have sep (j l : G) (he : v j = v l) (i : ι) : (j i : ℕ) ≤ l i := by
      by_contra! h
      have H : ((l i : ℕ) : ℝ) + 1 ≤ (j i : ℕ) := by exact_mod_cast h
      have h₁ := (hv j i).2; have h₂ := (hv l i).1
      rw [he] at h₁; dsimp [g] at h₁ h₂; nlinarith [mul_le_mul_of_nonneg_right H hs.le]
    have hinj : Function.Injective v := fun j l he => funext fun i =>
      Fin.ext (le_antisymm (sep j l he i) (sep l j he.symm i))
    simpa only [Fintype.card_fin, hcard] using Fintype.card_le_of_injective v hinj

/-- **Optimal total volume tends to the volume of the rectangle.**
For a finite list of nonnegative side lengths $L_i$, the volume summed over a smallest
axis-aligned open-cube cover of common side $s$ tends to $\prod_i L_i$ as $s\downarrow 0$.
By `least_count`, such a cover has $\prod_i(\lfloor L_i/s\rfloor+1)$ cubes. The summation counts
overlapping parts once for each cube that contains them.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.8, p. 115, asks for one nearly optimal cover. The limit over all positive cube sides
and use of the minimum cardinality are derived here. -/
theorem tendsto_optimal_volume (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Tendsto (fun s : ℝ => (↑(∏ i, (⌊L i / s⌋₊ + 1)) : ℝ) * s ^ Fintype.card ι)
      (𝓝[>] 0) (𝓝 (∏ i, L i)) := by
  have hi (i : ι) : Tendsto (fun s : ℝ => ((⌊L i / s⌋₊ : ℝ) + 1) * s) (𝓝[>] 0) (𝓝 (L i)) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun s : ℝ => L i + s) (𝓝[>] 0) (𝓝 (L i)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := L i)).add ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => L i)
      (h := fun s : ℝ => L i + s) tendsto_const_nhds hu
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (L i / s))).le
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have H := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (hL i) hs.le)); linarith
  simpa [Finset.prod_mul_distrib] using tendsto_finsetProd Finset.univ (fun i _ => hi i)

/-- **Finite equal open-cube covers with arbitrarily small excess volume.**
For any closed coordinate rectangle with finite, possibly zero, side lengths, and any
$\varepsilon,\delta>0$, there is a finite cover by axis-aligned open cubes of a common side
$0<s<\delta$ whose total volume is less than the volume of the rectangle plus $\varepsilon$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.3, Exercise 10.3.8, p. 115. The additional side cap and the strict excess bound are
derived here. -/
theorem exists_small_cover {a b : ι → ℝ} (hab : a ≤ b) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (s : ℝ) (k : ℕ) (u : Fin k → ι → ℝ), 0 < s ∧ s < δ ∧
      (∀ x ∈ Icc a b, ∃ j, ∀ i, x i ∈ Ioo (u j i) (u j i + s)) ∧
      k * s ^ Fintype.card ι < (∏ i, (b i - a i)) + ε := by
  have H := tendsto_optimal_volume (fun i => b i - a i) (fun i => sub_nonneg.mpr (hab i))
  have hlim := H.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hint : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨s, hs, hv⟩ := (hint.and hlim).exists
  obtain ⟨u, hu⟩ := (least_count hab hs.1).1
  exact ⟨s, _, u, hs.1, hs.2, hu, hv⟩

end OpenCubeCoverCount
