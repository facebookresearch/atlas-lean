/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTree
import Mathlib.MeasureTheory.Integral.Bochner.Set


/-!
# Positive boundary mass

For $n\ge2$ leaves and a boundary index $r\le n-2$ of finite epochs, the
ordered-prefix boundary mass is positive exactly when the LCA cutoff $g_r$ satisfies
$g_r\le\ell\le n$. Private lemmas establish ancestral containment,
positivity of feasible interval weights, and support of the allocation sum.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Theorems 1–3 (Eqs. 1–4), Corollaries 4–5, Eqs. 8–10, “An algorithm”,
Remark 6 and “Computing probabilities of unranked gene tree topologies”.
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent Finset

variable {n : ℕ}

private theorem ancestral_containment {n : ℕ} (G : RankedHistory n) {a b : ℕ}
    (hab : a ≤ b) (hb : b < n) :
    ∀ X ∈ blocksAfter G a, ∃ Y ∈ blocksAfter G b, X ⊆ Y := by
  induction b, hab using Nat.le_induction with
  | base => exact fun X hX => ⟨X, hX, Subset.rfl⟩
  | succ b hab ih =>
    obtain ⟨U, _, V, _, _, e⟩ := partitionsOf_getD_succ G hb
    simp [partitionsOf, blocksOf, show b < n by omega, hb] at e
    intro X hX
    obtain ⟨Y, hY, hXY⟩ := ih (by omega) X hX
    by_cases hYU : Y = U
    · exact ⟨U ∪ V, List.mem_toFinset.mp (e.symm ▸ mem_insert_self _ _),
        hXY.trans (hYU ▸ subset_union_left)⟩
    by_cases hYV : Y = V
    · exact ⟨U ∪ V, List.mem_toFinset.mp (e.symm ▸ mem_insert_self _ _),
        hXY.trans (hYV ▸ subset_union_right)⟩
    refine ⟨Y, ?_, hXY⟩
    have : Y ∈ insert (U ∪ V) (((blocksAfter G b).toFinset.erase U).erase V) :=
      mem_insert_of_mem (mem_erase.mpr ⟨hYV, mem_erase.mpr ⟨hYU, List.mem_toFinset.mpr hY⟩⟩)
    exact List.mem_toFinset.mp (e.symm ▸ this)

private theorem fits_prefix {n : ℕ} (P : List (Finset (Fin n))) (G : RankedHistory n)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n) (hf : fits P G b = true) :
    fits P G a = true := by
  simp only [fits, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hf ⊢
  intro X hX
  obtain ⟨Y, hY, hXY⟩ := ancestral_containment G hab hb X hX
  obtain ⟨Z, hZ, hYZ⟩ := hf Y hY
  exact ⟨Z, hZ, hXY.trans hYZ⟩

private theorem fits_coarsen {n : ℕ} (S G : RankedHistory n) {a b q : ℕ}
    (hab : a ≤ b) (hb : b < n) (hf : fits (blocksAfter S a) G q = true) :
    fits (blocksAfter S b) G q = true := by
  simp only [fits, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hf ⊢
  intro X hX
  obtain ⟨Y, hY, hXY⟩ := hf X hX
  obtain ⟨Z, hZ, hYZ⟩ := ancestral_containment S hab hb Y hY
  exact ⟨Z, hZ, hXY.trans hYZ⟩

private theorem fits_zero {n : ℕ} (S G : RankedHistory n) {r : ℕ} (hr : r < n) :
    fits (blocksAfter S r) G 0 = true := by
  apply fits_coarsen S G (Nat.zero_le r) hr
  simp [fits, blocksAfter]

private theorem intervalMass_continuous {n : ℕ} (P : List (Finset (Fin n)))
    (G : RankedHistory n) (q m : ℕ) : Continuous (intervalMass P G q m) := by
  induction m generalizing q with
  | zero => exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  | succ m ih =>
    simp only [intervalMass]
    split
    · have hc : Continuous (Function.uncurry (fun t u : ℝ =>
          Real.exp (-(totalRate P G q : ℝ) * (t * u)) *
            intervalMass P G (q + 1) m (t - t * u))) := by
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.mul continuous_snd))).mul
          ((ih (q + 1)).comp (continuous_fst.sub (continuous_fst.mul continuous_snd)))
      have hi := continuous_parametric_integral_of_continuous hc
        (μ := MeasureTheory.volume) (s := Set.Icc (0 : ℝ) 1) isCompact_Icc
      have he (t : ℝ) : (∫ u in (0 : ℝ)..t,
          Real.exp (-(totalRate P G q : ℝ) * u) * intervalMass P G (q + 1) m (t - u)) =
          t * ∫ u in Set.Icc (0 : ℝ) 1,
            Real.exp (-(totalRate P G q : ℝ) * (t * u)) *
              intervalMass P G (q + 1) m (t - t * u) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        simpa using (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
          (fun u => Real.exp (-(totalRate P G q : ℝ) * u) *
            intervalMass P G (q + 1) m (t - u)) t).symm
      simp_rw [he]
      exact continuous_id.mul hi
    · exact continuous_const

private theorem intervalMass_positive {n : ℕ} (P : List (Finset (Fin n))) (G : RankedHistory n)
    {q m : ℕ} {t : ℝ} (ht : 0 < t) (hq : q + m < n)
    (hf : fits P G (q + m) = true) : 0 < intervalMass P G q m t := by
  induction m generalizing q t with
  | zero => exact Real.exp_pos _
  | succ m ih =>
    rw [intervalMass, ite_eq_left ⟨by omega, fits_prefix P G (by omega) hq hf⟩]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((intervalMass_continuous P G (q + 1) m).comp
          (continuous_const.sub continuous_id))).intervalIntegrable 0 t
    · intro u hu
      exact mul_pos (Real.exp_pos _) (ih (sub_pos.mpr hu.2) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf))
    · exact ht

private theorem intervalMass_zero_of_infeasible {n : ℕ} (P : List (Finset (Fin n)))
    (G : RankedHistory n) {q m : ℕ} (hm : 0 < m) (hq : q + m < n)
    (hf : fits P G (q + m) ≠ true) (t : ℝ) : intervalMass P G q m t = 0 := by
  induction m generalizing q t with
  | zero => omega
  | succ m ih =>
    rw [intervalMass]
    split
    · rename_i h
      by_cases hzero : m = 0
      · exact (hf (by simpa [hzero] using h.2)).elim
      have hz (u : ℝ) : intervalMass P G (q + 1) m (t - u) = 0 :=
        ih (by omega) (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf) (t - u)
      simp_rw [hz, mul_zero]
      simp
    · rfl

private theorem intervalMass_support {n : ℕ} (P : List (Finset (Fin n))) (G : RankedHistory n)
    {q m : ℕ} (hm : 0 < m) (hq : q + m < n) {t : ℝ}
    (hp : 0 < intervalMass P G q m t) : fits P G (q + m) = true := by
  by_contra hf
  rw [intervalMass_zero_of_infeasible P G hm hq hf t] at hp
  exact lt_irrefl 0 hp

private theorem cutoff_feasible {n : ℕ} (S : DatedTree n) (G : RankedHistory n)
    {r ℓ : ℕ} (hr : r < n) (hℓ : ℓ ∈ Icc (minimumLineages S G r) n) :
    ∃ q, q < n ∧ n - q = ℓ ∧ fits (blocksAfter S.history r) G q = true := by
  have hn : 0 < n := by omega
  let F := (range n).filter fun q => fits (blocksAfter S.history r) G q
  have hF : F.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hn, fits_zero S.history G hr⟩⟩
  obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_sup F hF id
  obtain ⟨hq, hf⟩ := mem_filter.mp hq
  have hqn := mem_range.mp hq
  obtain ⟨hlow, hupp⟩ := mem_Icc.mp hℓ
  change n - F.sup id ≤ ℓ at hlow
  rw [he] at hlow
  have ha : n - ℓ ≤ q := by dsimp only [id] at hlow; omega
  exact ⟨n - ℓ, by omega, by omega, fits_prefix _ G ha hqn hf⟩

private theorem initial_fits {n : ℕ} (S G : RankedHistory n) {q : ℕ}
    (hq : q < n) (hf : fits (blocksAfter S 0) G q = true) : q = 0 := by
  by_contra hqzero
  have h1 : 1 < n := by omega
  have hf1 := fits_prefix _ G (by omega : 1 ≤ q) hq hf
  obtain ⟨U, hU, V, hV, hUV, e⟩ := partitionsOf_getD_succ G h1
  rw [partitionsOf_getD_zero] at hU hV
  obtain ⟨a, _, rfl⟩ := mem_image.mp hU
  obtain ⟨b, _, rfl⟩ := mem_image.mp hV
  have hmem : {a} ∪ {b} ∈ blocksAfter G 1 := by
    have hi := mem_insert_self ({a} ∪ {b})
      ((((partitionsOf G).getD 0 ∅).erase {a}).erase {b})
    rw [← e] at hi
    simpa [partitionsOf, blocksOf, h1] using hi
  simp only [fits, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hf1
  obtain ⟨Z, hZ, hsub⟩ := hf1 _ hmem
  simp only [blocksAfter, List.take_zero, List.foldl_nil] at hZ
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hZ
  have hac : a = c := by simpa using hsub (mem_union_left {b} (mem_singleton_self a))
  have hbc : b = c := by simpa using hsub (mem_union_right {a} (mem_singleton_self b))
  exact hUV (by rw [hac, hbc])

private theorem pathSum_positive_of_initial {n : ℕ} (G : RankedHistory n) {K : ℕ → ℝ}
    (hK : ∀ a, 0 ≤ K a) (es : List (List (Finset (Fin n)) × ℝ))
    (hs : ∀ e ∈ es, 0 ≤ e.2) {q : ℕ} (hq : q < n) (hp : 0 < K q) :
    0 < pathSum G K es q := by
  induction es generalizing q with
  | nil => exact hp
  | cons e es ih =>
    rcases e with ⟨P, t⟩
    rw [pathSum]
    apply lt_of_lt_of_le (b := intervalMass P G q 0 t * pathSum G K es (q + 0))
    · exact mul_pos (Real.exp_pos _) (by
        simpa using ih (fun e he => hs e (List.mem_cons_of_mem _ he)) hq hp)
    · apply single_le_sum (f := fun m : ℕ =>
        intervalMass P G q m t * pathSum G K es (q + m)) (a := 0)
      · intro m hm
        exact mul_nonneg (intervalMass_nonneg P G _ _ (hs _ List.mem_cons_self))
          (pathSum_nonneg G hK es (fun e he => hs e (List.mem_cons_of_mem _ he)) _)
      · exact mem_range.mpr (by omega)

private theorem pathSum_positive_support {n : ℕ} (G : RankedHistory n) {K : ℕ → ℝ}
    (hK : ∀ a, 0 ≤ K a) (es : List (List (Finset (Fin n)) × ℝ))
    (hs : ∀ e ∈ es, 0 ≤ e.2) (P : List (Finset (Fin n)))
    (hc : ∀ e ∈ es, ∀ a, fits e.1 G a = true → fits P G a = true)
    {q : ℕ} (hq : q < n) (hf : fits P G q = true) (hp : 0 < pathSum G K es q) :
    ∃ a, q ≤ a ∧ a < n ∧ fits P G a = true ∧ 0 < K a := by
  induction es generalizing q with
  | nil => exact ⟨q, le_rfl, hq, hf, hp⟩
  | cons e es ih =>
    rcases e with ⟨Q, t⟩
    rw [pathSum] at hp
    have hnn (m : ℕ) (_ : m ∈ range (n - q)) :
        0 ≤ intervalMass Q G q m t * pathSum G K es (q + m) :=
      mul_nonneg (intervalMass_nonneg Q G _ _ (hs _ List.mem_cons_self))
        (pathSum_nonneg G hK es (fun e he => hs e (List.mem_cons_of_mem _ he)) _)
    obtain ⟨m, hm, hpos⟩ := (sum_pos_iff_of_nonneg hnn).mp hp
    have hqm : q + m < n := by have := mem_range.mp hm; omega
    have hpair : 0 < intervalMass Q G q m t ∧ 0 < pathSum G K es (q + m) :=
      (mul_pos_iff.mp hpos).resolve_right fun h =>
        (not_lt_of_ge (intervalMass_nonneg Q G _ _ (hs _ List.mem_cons_self))) h.1
    have hip := hpair.1
    have hpp := hpair.2
    have hfit : fits P G (q + m) = true := by
      by_cases hmzero : m = 0
      · simpa [hmzero] using hf
      · exact hc _ List.mem_cons_self _ (intervalMass_support Q G (by omega) hqm hip)
    obtain ⟨a, hqa, ha, hfa, hka⟩ := ih
      (fun e he => hs e (List.mem_cons_of_mem _ he))
      (fun e he => hc e (List.mem_cons_of_mem _ he)) hqm hfit hpp
    exact ⟨a, (Nat.le_add_right q m).trans hqa, ha, hfa, hka⟩

private theorem epoch_duration {n : ℕ} (S : DatedTree n) (j : Fin (n - 2)) : 0 < (epoch S j).2 := by
  exact sub_pos.mpr (S.increasing (show (⟨j.val, by omega⟩ : Fin (n - 1)) <
    ⟨j.val + 1, by omega⟩ from by simp [Fin.lt_def]))

private theorem epochs_member {n : ℕ} (S : DatedTree n) {r : ℕ}
    {e : List (Finset (Fin n)) × ℝ}
    (he : e ∈ (((List.finRange (n - 2)).map (epoch S)).take r)) :
    ∃ j : Fin (n - 2), j.val < r ∧ e = epoch S j := by
  obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp he
  have hlen : ((List.finRange (n - 2)).map (epoch S)).length = n - 2 := by simp
  have hir : i < r := lt_of_lt_of_le hi (min_le_left _ _)
  have hin : i < n - 2 := by rw [hlen] at hi; omega
  refine ⟨⟨i, hin⟩, hir, ?_⟩
  rw [List.getElem_map, List.getElem_finRange] at he
  exact he.symm

/-- **Positivity of the boundary mass of a ranked history.** For $n\ge2$ leaves and
$0\le r\le n-2$ finite epochs,
$B_r(\ell)>0$ if and only if $g_r\le\ell\le n$. Here $B_r$ is the ordered-prefix boundary
mass and $g_r$ the LCA cutoff for that history on the dated tree with strictly ordered ages. -/
public theorem boundaryMass_pos_iff (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n)
    {r ℓ : ℕ} (hr : r ≤ n - 2) :
    0 < boundaryMass S G r ℓ ↔ ℓ ∈ Icc (minimumLineages S G r) n
    := by
  have hrn : r < n := by omega
  have hnn (a : ℕ) : (0 : ℝ) ≤ if n - a = ℓ then 1 else 0 := by split <;> norm_num
  have hs (k : ℕ) : ∀ e ∈ (((List.finRange (n - 2)).map (epoch S)).take k), 0 ≤ e.2 := by
    intro e he
    obtain ⟨j, _, rfl⟩ := epochs_member S he
    exact (epoch_duration S j).le
  constructor
  · intro hp
    obtain ⟨a, _, ha, hf, hka⟩ := pathSum_positive_support G hnn _ (hs r)
      (blocksAfter S.history r) (fun e he a hf => by
        obtain ⟨j, hj, rfl⟩ := epochs_member S he
        exact fits_coarsen S.history G (by omega) hrn hf)
      (by omega : 0 < n) (fits_zero S.history G hrn) hp
    have he : n - a = ℓ := by split at hka <;> first | assumption | norm_num at hka
    exact mem_Icc.mpr ⟨he ▸ minimumLineages_le S G ha hf, by omega⟩
  · intro hℓ
    obtain ⟨q, hq, he, hf⟩ := cutoff_feasible S G hrn hℓ
    cases r with
    | zero =>
      have hqzero := initial_fits S.history G hq hf
      rw [boundaryMass_initial]
      have hnℓ : n = ℓ := by simpa [hqzero] using he
      simp [hnℓ]
    | succ k =>
      have hk : k < n - 2 := by omega
      let j : Fin (n - 2) := ⟨k, hk⟩
      have ht := epoch_duration S j
      have htake : (((List.finRange (n - 2)).map (epoch S)).take (k + 1)) =
          (((List.finRange (n - 2)).map (epoch S)).take k) ++ [epoch S j] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hk),
          List.getElem_map, List.getElem_finRange]
        rfl
      rw [boundaryMass, htake, pathSum_append_epoch]
      apply pathSum_positive_of_initial G
      · intro a
        exact sum_nonneg fun m _ => mul_nonneg
          (intervalMass_nonneg _ G a m ht.le) (hnn (a + m))
      · exact hs k
      · omega
      · have hterm : 0 < intervalMass (epoch S j).1 G 0 q (epoch S j).2 *
            (if n - (0 + q) = ℓ then (1 : ℝ) else 0) := by
          simpa [he] using intervalMass_positive (epoch S j).1 G ht
            (by simpa using hq) (by simpa [epoch, j] using hf)
        apply lt_of_lt_of_le hterm
        exact single_le_sum (f := fun m : ℕ => intervalMass (epoch S j).1 G 0 m (epoch S j).2 *
          (if n - (0 + m) = ℓ then (1 : ℝ) else 0))
          (fun m _ => mul_nonneg (intervalMass_nonneg _ G 0 m ht.le) (hnn (0 + m)))
          (mem_range.mpr (by simpa using hq))

end Domains.Biology.PopulationGenetics.RankedGeneTree
