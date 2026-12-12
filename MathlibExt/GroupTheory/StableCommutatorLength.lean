/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.CommutatorWidthRatioKourovka16Problem8
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Subadditive

/-!
# Commutator length and stable commutator length

The commutator length of an element `x` of a group is the least number of commutators
`aba⁻¹b⁻¹` whose product is `x`, and `⊤` when `x` lies outside the derived subgroup. The stable
commutator length of `g` is the infimum over `n ≥ 1` of `commutatorLength (gⁿ) / n`, with values
in `[0, ∞]`.

## Main results

* `commutatorLength_eq_top_iff`, `isLeast_commutatorLength`, `commutatorLength_one`: the
  commutator length is finite exactly on `[G, G]`, where it is the least number of commutators,
  and it vanishes at the identity.
* `commutatorLength_mul_le`: subadditivity.
* `tendsto_commutatorLength_pow_div`, `stableCommutatorLength_lt_top`: for `g ∈ [G, G]` the
  stable commutator length is the finite limit of `commutatorLength (gⁿ) / n`.
* `stableCommutatorLength_eq_div`: if `gᵐ ∈ [G, G]` with `m ≥ 1`, the stable commutator length
  of `g` is that of `gᵐ` divided by `m`.
* `stableCommutatorLength_eq_top`: it is `⊤` when no positive power of `g` lies in `[G, G]`.

## References

* D. Calegari, *scl*, MSJ Memoirs 20, Mathematical Society of Japan, 2009,
  <https://math.uchicago.edu/~dannyc/books/scl/scl.pdf>, §2.1, Definitions 2.1 and 2.2 and the
  paragraph after Definition 2.2, pp. 13–14.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.StableCommutatorLength

open MathlibExt.GroupTheory.CommutatorWidthRatioKourovka16Problem8Wanted (IsProductOfCommutators)
open Filter Topology
open scoped ENNReal commutatorElement

variable {G : Type*} [Group G]

/-- **Commutator length.** For an element `x` of a group `G`, `commutatorLength x` is the
infimum, in `ℕ∞`, of the natural numbers `k` such that `x` is a product of at most `k`
commutators `aba⁻¹b⁻¹`; the infimum of the empty set is `⊤`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), Definition 2.1 and the convention
`cl(a) = ∞` for `a ∉ [G, G]` that follows it, p. 13. -/
noncomputable def commutatorLength (x : G) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsProductOfCommutators k x), (k : ℕ∞)

/-- **Stable commutator length.** For an element `g` of a group `G`,
`stableCommutatorLength g` is the infimum over `n ≥ 1` of `commutatorLength (gⁿ) / n`, computed
in `[0, ∞]`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), Definition 2.2 and the following paragraph,
pp. 13–14, define the limit and its extension. The equivalent infimum formulation is derived
here; see `tendsto_commutatorLength_pow_div`, `stableCommutatorLength_eq_div`, and
`stableCommutatorLength_eq_top`. -/
noncomputable def stableCommutatorLength (g : G) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n), (commutatorLength (g ^ n) : ℝ≥0∞) / n

private lemma commutatorLength_le {k : ℕ} {x : G} (h : IsProductOfCommutators k x) :
    commutatorLength x ≤ k := by
  unfold commutatorLength
  exact iInf₂_le k h

private lemma le_commutatorLength {a : ℕ∞} {x : G}
    (h : ∀ k : ℕ, IsProductOfCommutators k x → a ≤ k) : a ≤ commutatorLength x := by
  unfold commutatorLength
  exact le_iInf₂ h

private lemma stableCommutatorLength_le {g : G} {n : ℕ} (hn : 0 < n) :
    stableCommutatorLength g ≤ (commutatorLength (g ^ n) : ℝ≥0∞) / n := by
  unfold stableCommutatorLength
  exact iInf₂_le n hn

private lemma le_stableCommutatorLength {a : ℝ≥0∞} {g : G}
    (h : ∀ n : ℕ, 0 < n → a ≤ (commutatorLength (g ^ n) : ℝ≥0∞) / n) :
    a ≤ stableCommutatorLength g := by
  unfold stableCommutatorLength
  exact le_iInf₂ h

private lemma isProductOfCommutators_mul {m n : ℕ} {x y : G}
    (hx : IsProductOfCommutators m x) (hy : IsProductOfCommutators n y) :
    IsProductOfCommutators (m + n) (x * y) := by
  obtain ⟨l₁, h₁, rfl⟩ := hx
  obtain ⟨l₂, h₂, rfl⟩ := hy
  exact ⟨l₁ ++ l₂, by simp only [List.length_append]; omega, by
    simp only [List.map_append, List.prod_append]⟩

private lemma isProductOfCommutators_commutator (a b : G) : IsProductOfCommutators 1 ⁅a, b⁆ :=
  ⟨[(a, b)], le_rfl, by simp [commutatorElement_def]⟩

private lemma mem_commutator_of_isProductOfCommutators {n : ℕ} {x : G}
    (hx : IsProductOfCommutators n x) : x ∈ commutator G := by
  obtain ⟨l, -, rfl⟩ := hx
  refine (commutator G).list_prod_mem fun y hy ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
  rw [← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma exists_isProductOfCommutators {x : G} (hx : x ∈ commutator G) :
    ∃ n, IsProductOfCommutators n x := by
  rw [commutator_eq_closure] at hx
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨0, [], le_rfl, rfl⟩
  | mul_left a ha y _ ih =>
    obtain ⟨u, v, rfl⟩ := ha
    obtain ⟨n, hn⟩ := ih
    exact ⟨1 + n, isProductOfCommutators_mul (isProductOfCommutators_commutator u v) hn⟩
  | inv_mul_cancel a ha y _ ih =>
    obtain ⟨u, v, rfl⟩ := ha
    obtain ⟨n, hn⟩ := ih
    rw [commutatorElement_inv]
    exact ⟨1 + n, isProductOfCommutators_mul (isProductOfCommutators_commutator v u) hn⟩

private lemma exists_commutatorLength_eq {x : G} (hx : x ∈ commutator G) :
    ∃ k : ℕ, commutatorLength x = k ∧ IsProductOfCommutators k x ∧
      ∀ j, IsProductOfCommutators j x → k ≤ j := by
  classical
  have h := exists_isProductOfCommutators hx
  refine ⟨Nat.find h, le_antisymm (commutatorLength_le (Nat.find_spec h)) ?_, Nat.find_spec h,
    fun j hj ↦ Nat.find_min' h hj⟩
  exact le_commutatorLength fun j hj ↦ by exact_mod_cast Nat.find_min' h hj

/-- **Commutator length is finite exactly on the derived subgroup.** For `x` in a group `G`,
`commutatorLength x = ⊤` if and only if `x ∉ [G, G]`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), Definition 2.1 (the commutator length of
`a ∈ [G, G]`, a number of commutators) and the convention `cl(a) = ∞` for `a ∉ [G, G]`, p. 13. -/
theorem commutatorLength_eq_top_iff (x : G) : commutatorLength x = ⊤ ↔ x ∉ commutator G := by
  refine ⟨fun h hx ↦ ?_, fun hx ↦ top_le_iff.mp (le_commutatorLength fun k hk ↦
    absurd (mem_commutator_of_isProductOfCommutators hk) hx)⟩
  obtain ⟨k, hk, -⟩ := exists_commutatorLength_eq hx
  exact ENat.natCast_ne_top k (hk ▸ h)

/-- **Commutator length is the least number of commutators.** For `x` in the derived subgroup
`[G, G]` of a group `G`, the natural number `(commutatorLength x).toNat` is the least `k` such
that `x = [a₁, b₁] ⋯ [a_k, b_k]` for some `aᵢ, bᵢ ∈ G`, where `[a, b] = aba⁻¹b⁻¹` and the empty
product is `1`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), Definition 2.1, p. 13. -/
theorem isLeast_commutatorLength {x : G} (hx : x ∈ commutator G) :
    IsLeast {k : ℕ | ∃ a b : Fin k → G, (List.ofFn fun i ↦ ⁅a i, b i⁆).prod = x}
      (commutatorLength x).toNat := by
  obtain ⟨k, hk, ⟨l, hlk, hlx⟩, hmin⟩ := exists_commutatorLength_eq hx
  rw [hk, ENat.toNat_natCast]
  obtain rfl : l.length = k := le_antisymm hlk (hmin _ ⟨l, le_rfl, hlx⟩)
  refine ⟨⟨fun i ↦ (l.get i).1, fun i ↦ (l.get i).2, ?_⟩, fun j ⟨a, b, hab⟩ ↦
    hmin j ⟨List.ofFn fun i ↦ (a i, b i), by simp, ?_⟩⟩
  · rw [← hlx, ← List.ofFn_getElem_eq_map]
    simp [commutatorElement_def]
  · rw [← hab, List.map_ofFn]
    simp [Function.comp_def, commutatorElement_def]

/-- **Commutator length of the identity.** `commutatorLength (1 : G) = 0`. Derived here from
Definition 2.1 of D. Calegari, *scl*, MSJ Memoirs 20 (2009), p. 13, with the empty product. -/
@[simp]
theorem commutatorLength_one : commutatorLength (1 : G) = 0 :=
  nonpos_iff_eq_zero.mp (by exact_mod_cast commutatorLength_le (⟨[], le_rfl, rfl⟩ :
    IsProductOfCommutators 0 (1 : G)))

/-- **Subadditivity of commutator length.** For all `x, y` in a group `G`,
`commutatorLength (x * y) ≤ commutatorLength x + commutatorLength y` in `ℕ∞`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), p. 14, states the case `x = aᵐ`, `y = aⁿ`
(subadditivity of `n ↦ cl(aⁿ)`); the inequality for arbitrary `x` and `y` is derived here. -/
theorem commutatorLength_mul_le (x y : G) :
    commutatorLength (x * y) ≤ commutatorLength x + commutatorLength y := by
  by_cases hx : x ∈ commutator G
  · by_cases hy : y ∈ commutator G
    · obtain ⟨k, hk, hkx, -⟩ := exists_commutatorLength_eq hx
      obtain ⟨j, hj, hjy, -⟩ := exists_commutatorLength_eq hy
      rw [hk, hj, ← Nat.cast_add]
      exact commutatorLength_le (isProductOfCommutators_mul hkx hjy)
    · rw [(commutatorLength_eq_top_iff y).mpr hy, add_top]
      exact le_top
  · rw [(commutatorLength_eq_top_iff x).mpr hx, top_add]
    exact le_top

private lemma commutatorLength_pow_le (x : G) (j : ℕ) :
    commutatorLength (x ^ j) ≤ j * commutatorLength x := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc commutatorLength (x ^ (j + 1)) ≤ commutatorLength (x ^ j) + commutatorLength x := by
          rw [pow_succ]; exact commutatorLength_mul_le _ _
      _ ≤ j * commutatorLength x + commutatorLength x := by gcongr
      _ = (j + 1 : ℕ) * commutatorLength x := by push_cast; ring

/-- **Stable commutator length is a limit.** For `g` in the derived subgroup `[G, G]` of a group
`G`, `commutatorLength (gⁿ) / n` tends to `stableCommutatorLength g` as `n → ∞`, in `[0, ∞]`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), Definition 2.2 and the paragraph after it,
pp. 13–14, which define `scl(g)` as this limit and note that it exists because `n ↦ cl(gⁿ)` is
nonnegative and subadditive. That the limit is the infimum over `n ≥ 1` is Fekete's lemma
(Mathlib's `Subadditive.tendsto_lim`). -/
theorem tendsto_commutatorLength_pow_div {g : G} (hg : g ∈ commutator G) :
    Tendsto (fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ≥0∞) / n) atTop
      (𝓝 (stableCommutatorLength g)) := by
  set u : ℕ → ℝ := fun n ↦ ((commutatorLength (g ^ n)).toNat : ℝ) with hu
  have hfin (n : ℕ) : commutatorLength (g ^ n) = ((commutatorLength (g ^ n)).toNat : ℕ∞) :=
    (ENat.natCast_toNat fun h ↦
      (commutatorLength_eq_top_iff _).mp h (Subgroup.pow_mem _ hg n)).symm
  have hsub : Subadditive u := by
    intro m n
    have h := commutatorLength_mul_le (g ^ m) (g ^ n)
    rw [← pow_add, hfin (m + n), hfin m, hfin n, ← Nat.cast_add, Nat.cast_le] at h
    simp only [hu]
    exact_mod_cast h
  have hbdd : BddBelow (Set.range fun n ↦ u n / n) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hterm (n : ℕ) (hn : 0 < n) :
      (commutatorLength (g ^ n) : ℝ≥0∞) / n = ENNReal.ofReal (u n / n) := by
    rw [hfin n, ENat.toENNReal_coe, ENNReal.ofReal_div_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hlim := ENNReal.tendsto_ofReal (hsub.tendsto_lim hbdd)
  have hL : stableCommutatorLength g = ENNReal.ofReal hsub.lim := by
    refine le_antisymm (ge_of_tendsto hlim ?_) (le_stableCommutatorLength fun n hn ↦ ?_)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← hterm n hn]
      exact stableCommutatorLength_le hn
    · rw [hterm n hn]
      exact ENNReal.ofReal_le_ofReal (hsub.lim_le_div hbdd hn.ne')
  rw [hL]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hterm n hn).symm

/-- **Stable commutator length is finite on the derived subgroup.** For `g` in the derived
subgroup `[G, G]` of a group `G`, `stableCommutatorLength g < ⊤`, so it lies in `[0, ∞)`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), Definition 2.2, p. 13, where `scl(g)` is a
real limit; finiteness is derived here. -/
theorem stableCommutatorLength_lt_top {g : G} (hg : g ∈ commutator G) :
    stableCommutatorLength g < ⊤ := by
  refine (stableCommutatorLength_le one_pos).trans_lt ?_
  rw [pow_one, Nat.cast_one, div_one, ENat.toENNReal_lt_top, lt_top_iff_ne_top]
  exact fun h ↦ (commutatorLength_eq_top_iff g).mp h hg

/-- **Stable commutator length through a power.** For `g` in a group `G` and `m ≥ 1` with
`gᵐ ∈ [G, G]`, `stableCommutatorLength g = stableCommutatorLength (gᵐ) / m`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), p. 14, which defines `scl(a) = scl(aⁿ)/n`
for `a ∉ [G, G]` with `aⁿ ∈ [G, G]`. That this agrees with the infimum, for every such
exponent, is derived here. -/
theorem stableCommutatorLength_eq_div {g : G} {m : ℕ} (hm : 0 < m)
    (hgm : g ^ m ∈ commutator G) :
    stableCommutatorLength g = stableCommutatorLength (g ^ m) / m := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have ha : Tendsto (fun k : ℕ ↦ (commutatorLength (g ^ (m * k)) : ℝ≥0∞) / ((m * k : ℕ) : ℝ≥0∞))
      atTop (𝓝 (stableCommutatorLength (g ^ m) / m)) := by
    refine (ENNReal.Tendsto.div_const (tendsto_commutatorLength_pow_div hgm)
      (Or.inr hm0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [pow_mul, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top k)) (Or.inl (ENNReal.natCast_ne_top m)),
      mul_comm (m : ℝ≥0∞)⁻¹]
  refine le_antisymm (ge_of_tendsto ha ?_) (le_stableCommutatorLength fun n hn ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact stableCommutatorLength_le (Nat.mul_pos hm hk)
  · refine le_of_tendsto (ha.comp (tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left j hn)
      tendsto_id)) ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    simp only [Function.comp_apply]
    have hmj : 0 < m * j := Nat.mul_pos hm hj
    have hpow : g ^ (m * (n * j)) = (g ^ n) ^ (m * j) := by
      rw [← pow_mul, show m * (n * j) = n * (m * j) by ring]
    have hcast : ((m * (n * j) : ℕ) : ℝ≥0∞) = ((m * j : ℕ) : ℝ≥0∞) * n := by push_cast; ring
    rw [hpow, hcast, ← ENNReal.mul_div_mul_left (commutatorLength (g ^ n) : ℝ≥0∞) n
      (by exact_mod_cast hmj.ne') (ENNReal.natCast_ne_top _)]
    refine ENNReal.div_le_div_right ?_ _
    calc (commutatorLength ((g ^ n) ^ (m * j)) : ℝ≥0∞)
        ≤ ((((m * j : ℕ) : ℕ∞) * commutatorLength (g ^ n) : ℕ∞) : ℝ≥0∞) :=
          ENat.toENNReal_le.mpr (commutatorLength_pow_le (g ^ n) (m * j))
      _ = ((m * j : ℕ) : ℝ≥0∞) * (commutatorLength (g ^ n) : ℝ≥0∞) := by
          rw [ENat.toENNReal_mul, ENat.toENNReal_coe]

/-- **Infinite stable commutator length.** For `g` in a group `G` such that no power `gᵐ` with
`m ≥ 1` lies in `[G, G]`, `stableCommutatorLength g = ⊤`.

Source: D. Calegari, *scl*, MSJ Memoirs 20 (2009), p. 14, the convention `scl(a) = ∞` for
these elements (stated there in terms of `H₁(G; ℚ)`). -/
theorem stableCommutatorLength_eq_top {g : G} (h : ∀ m, 0 < m → g ^ m ∉ commutator G) :
    stableCommutatorLength g = ⊤ := by
  refine top_le_iff.mp (le_stableCommutatorLength fun n hn ↦ ?_)
  rw [(commutatorLength_eq_top_iff _).mpr (h n hn), ENat.toENNReal_top,
    ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

end MathlibExt.GroupTheory.StableCommutatorLength
