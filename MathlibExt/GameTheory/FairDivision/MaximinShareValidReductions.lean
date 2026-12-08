/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.GroupwiseMaximinShare
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Valid reductions for the maximin share

The agents form a finite type `ι` of `n` agents and the goods are `Fin m`, the goods
`g₁, …, gₘ` of the source being `0, …, m - 1`. Agent `k` values a good `g` at `v k g ≥ 0` and a
bundle additively, and the instance is ordered: every agent's values are nonincreasing along the
goods. Garg and Taki show that giving one agent `i` the bundle `{g₁}`, `{gₙ, gₙ₊₁}` or
`{g₂ₙ₋₁, g₂ₙ, g₂ₙ₊₁}` does not lower the maximin share of any other agent `j`, computed for the
remaining goods and the `n - 1` other agents. So if agent `i` values that bundle at least `α`
times its maximin share, an allocation of the remaining goods that gives every other agent at
least `α` times that maximin share completes to an `α`-MMS allocation.

## Main results

* `maximinShare_le_restrictedMaximinShare_and_alphaMMS`: the three valid reductions.

## Implementation notes

An allocation `X : Fin m → ι` gives agent `i` the bundle `S` when `X g = i` exactly for `g ∈ S`.
The maximin share of `j ≠ i` for the remaining goods with the `n - 1` other agents is then
`restrictedMaximinShare v X (Finset.univ.erase i) j`, the maximin share of `j` restricted to the
group of agents other than `i`.

The three bundles are the cases `s = 0, 1, 2` of the block of goods with (`0`-based) indices from
`s (n - 1)` to `s n`, for which `maximinShare_le_restrictedMaximinShare_of_mem_Icc_iff` proves the
statement for every `s` with `s n < m`. The proof is Garg and Taki's. Take a partition of the goods
into `n` bundles, each of which `j` values at least its maximin share. The first `s n + 1` goods
put at least `s + 1` goods into one of its bundles, by the pigeonhole principle. The goods of that
bundle among them but outside the block come before the block, so `j` values each of them at least
as much as any good of the block, and there are enough of them to replace every good of the block
that lies in another bundle. Deleting the bundle, and putting its other goods into any remaining
bundle, leaves `n - 1` bundles of the remaining goods, each worth at least the maximin share to `j`.

Public helpers: `maximinShare_le_restrictedMaximinShare_of_mem_Icc_iff` and
`forall_mul_maximinShare_le_value_of_le_restrictedMaximinShare`.

## References

* J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
  Intelligence 300 (2021), 103547; numbering of arXiv:1903.00029v2 (the version read).
* M. Ghodsi, M. HajiAghayi, M. Seddighin, S. Seddighin and H. Yami, *Fair allocation of indivisible
  goods: improvements and generalizations*, Proceedings of the 2018 ACM Conference on Economics
  and Computation (EC 2018); numbering of arXiv:1704.00222v3 (the version read).
* U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
  WINE 2021; numbering of arXiv:2104.04977v2 (the version read).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι : Type*}

section Helpers

variable [DecidableEq ι]

private theorem mem_bundle_iff' {γ : Type*} [Fintype γ] (A : γ → ι) (l : ι) (g : γ) :
    g ∈ bundle A l ↔ A g = l := by
  simp [bundle]

-- Some allocation gives agent `i` at least `maximinShare v i` from every bundle: an optimal
-- partition for `i`. It is private, under its own name, so as not to clash with a public
-- statement of the same fact: `exists_forall_maximinShare_le` of #25761 states it and replaces
-- this copy once it merges.
private theorem exists_forall_maximinShare_le_bundleValue [Fintype ι] [Nonempty ι] {γ : Type*}
    [Fintype γ]
    [DecidableEq γ] (v : ι → γ → ℝ) (i : ι) :
    ∃ A : γ → ι, ∀ j, maximinShare v i ≤ bundleValue v i (bundle A j) := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold maximinShare
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image fun A : γ → ι =>
      (Finset.univ.image fun j : ι => bundleValue v i (bundle A j)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨A, fun j => ?_⟩
  rw [← hA]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

-- A sum over the elements of a subtype satisfying a condition is the sum over the filter.
private theorem sum_filter_subtype {γ : Type*} [Fintype γ] (p q : γ → Prop) [DecidablePred p]
    [DecidablePred q] (f : γ → ℝ) :
    ∑ g ∈ (Finset.univ : Finset (Subtype p)).filter (fun g => q g.1), f g.1 =
      ∑ g ∈ (Finset.univ.filter q).filter p, f g := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp)
      (fun g => if q g then f g else 0),
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun g _ => by by_cases hp : p g <;> by_cases hq : q g <;> simp [hp, hq]

-- The exchange: let every bundle of `P` be worth at least `t` under `w ≥ 0`, and let `φ` send the
-- goods of `T` outside the bundle `P k`, injectively, to goods of that bundle outside `T` that are
-- worth at least as much. Then the goods outside `T` can be divided among the indices other than
-- `k`, by `Q`, so that every part is worth at least `t`.
private theorem exists_forall_le_sum_filter_of_injOn {γ : Type*} [Fintype γ] [DecidableEq γ]
    (w : γ → ℝ) (hw : ∀ g, 0 ≤ w g) (P : γ → ι) {t : ℝ}
    (hP : ∀ l, t ≤ ∑ g ∈ bundle P l, w g) (T : Finset γ) (k l₀ : ι) (hl₀ : l₀ ≠ k)
    (φ : γ → γ) (hφ : ∀ x ∈ T, P x ≠ k → φ x ∉ T ∧ P (φ x) = k ∧ w x ≤ w (φ x))
    (hinj : Set.InjOn φ {x | x ∈ T ∧ P x ≠ k}) :
    ∃ Q : γ → ι, (∀ g, Q g ≠ k) ∧
      ∀ l, l ≠ k → t ≤ ∑ g ∈ (bundle Q l).filter (fun g => g ∉ T), w g := by
  classical
  let C : Finset γ := T.filter (fun x => P x ≠ k)
  let Q : γ → ι := fun g =>
    if h : ∃ x ∈ C, φ x = g then P h.choose else if P g ≠ k then P g else l₀
  have hQ₁ : ∀ x, x ∈ T → P x ≠ k → Q (φ x) = P x := by
    intro x hxT hxk
    have h : ∃ x' ∈ C, φ x' = φ x := ⟨x, Finset.mem_filter.2 ⟨hxT, hxk⟩, rfl⟩
    simp only [Q, dite_eq_left h]
    have hc := h.choose_spec
    have hcC := Finset.mem_filter.1 hc.1
    rw [hinj ⟨hcC.1, hcC.2⟩ ⟨hxT, hxk⟩ hc.2]
  have hQ₂ : ∀ g, P g ≠ k → Q g = P g := by
    intro g hgk
    have h : ¬ ∃ x ∈ C, φ x = g := by
      rintro ⟨x, hx, rfl⟩
      have hxC := Finset.mem_filter.1 hx
      exact hgk (hφ x hxC.1 hxC.2).2.1
    simp only [Q, dite_eq_right h, ite_eq_left hgk]
  refine ⟨Q, fun g => ?_, fun l hl => ?_⟩
  · simp only [Q]
    split_ifs with h h'
    · exact (Finset.mem_filter.1 h.choose_spec.1).2
    · exact h'
    · exact hl₀
  · set U := (bundle P l).filter (fun g => g ∉ T) with hU
    set W := T.filter (fun x => P x = l) with hW
    have hWk : ∀ x ∈ W, x ∈ T ∧ P x ≠ k := fun x hx => by
      have hx' := Finset.mem_filter.1 hx
      exact ⟨hx'.1, by rw [hx'.2]; exact hl⟩
    have hsplit : ∑ g ∈ bundle P l, w g = ∑ g ∈ U, w g + ∑ x ∈ W, w x := by
      rw [← Finset.sum_filter_add_sum_filter_not (bundle P l) (fun g => g ∉ T)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [Finset.mem_filter, mem_bundle_iff', not_not, hW]
      exact and_comm
    have hdisj : Disjoint U (W.image φ) := by
      rw [Finset.disjoint_left]
      intro g hgU hgV
      obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.1 hgV
      have h1 : P (φ x) = l := (mem_bundle_iff' P l _).1 (Finset.mem_filter.1 hgU).1
      have h2 := (hφ x (hWk x hxW).1 (hWk x hxW).2).2.1
      exact hl (h1.symm.trans h2)
    have hsub : U ∪ W.image φ ⊆ (bundle Q l).filter (fun g => g ∉ T) := by
      intro g hg
      rcases Finset.mem_union.1 hg with hgU | hgV
      · have hU' := Finset.mem_filter.1 hgU
        have hPl : P g = l := (mem_bundle_iff' P l g).1 hU'.1
        refine Finset.mem_filter.2 ⟨(mem_bundle_iff' Q l g).2 ?_, hU'.2⟩
        rw [hQ₂ g (by rw [hPl]; exact hl), hPl]
      · obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.1 hgV
        obtain ⟨hxT, hxk⟩ := hWk x hxW
        refine Finset.mem_filter.2 ⟨(mem_bundle_iff' Q l _).2 ?_, (hφ x hxT hxk).1⟩
        rw [hQ₁ x hxT hxk]
        exact (Finset.mem_filter.1 hxW).2
    have hV : ∑ g ∈ W.image φ, w g = ∑ x ∈ W, w (φ x) :=
      Finset.sum_image fun x hx y hy hxy => hinj (hWk x hx) (hWk y hy) hxy
    calc t ≤ ∑ g ∈ bundle P l, w g := hP l
      _ = ∑ g ∈ U, w g + ∑ x ∈ W, w x := hsplit
      _ ≤ ∑ g ∈ U, w g + ∑ x ∈ W, w (φ x) := by
          gcongr with x hx
          exact (hφ x (hWk x hx).1 (hWk x hx).2).2.2
      _ = ∑ g ∈ U ∪ W.image φ, w g := by rw [Finset.sum_union hdisj, hV]
      _ ≤ ∑ g ∈ (bundle Q l).filter (fun g => g ∉ T), w g :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hw g

end Helpers

section Reductions

variable [Fintype ι] [DecidableEq ι]

-- The block of `s + 1` goods with (`0`-based) indices from `s (n - 1)` to `s n`, for `n` agents
-- and `s n < m`: if `X` gives agent `i` exactly these goods, then every agent `j ≠ i` with
-- nonnegative, nonincreasing values has maximin share at most its maximin share for the other
-- goods with the other `n - 1` agents.
theorem maximinShare_le_restrictedMaximinShare_of_mem_Icc_iff [Nonempty ι] {m : ℕ}
    (v : ι → Fin m → ℝ) (X : Fin m → ι) {i j : ι} (hji : j ≠ i) (hv : ∀ g, 0 ≤ v j g)
    (hord : Antitone (v j)) (s : ℕ) (hm : s * Fintype.card ι < m)
    (hX : ∀ g : Fin m, X g = i ↔
      (g : ℕ) ∈ Finset.Icc (s * (Fintype.card ι - 1)) (s * Fintype.card ι)) :
    maximinShare v j ≤ restrictedMaximinShare v X (Finset.univ.erase i)
      ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩ := by
  classical
  set n := Fintype.card ι with hn
  have hn1 : 1 ≤ n := Fintype.card_pos
  obtain ⟨P, hP⟩ := exists_forall_maximinShare_le_bundleValue v j
  -- The first `s n + 1` goods put more than `s` goods into one bundle `P k`.
  set D : Finset (Fin m) := Finset.univ.filter (fun g => (g : ℕ) ≤ s * n) with hD
  have hDcard : D.card = s * n + 1 := by
    have hmap : D.map Fin.valEmbedding = Finset.range (s * n + 1) := by
      ext a
      simp only [hD, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨g, hg, rfl⟩
        omega
      · intro ha
        exact ⟨⟨a, by omega⟩, by simp only; omega, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := D) (t := (Finset.univ : Finset ι)) (f := P) (n := s)
    (fun _ _ => Finset.mem_univ _) (by rw [Finset.card_univ, hDcard, ← hn, mul_comm]; omega)
  set T : Finset (Fin m) := Finset.univ.filter (fun g => X g = i) with hT
  set A : Finset (Fin m) := D.filter (fun g => P g = k) with hA
  set C : Finset (Fin m) := T.filter (fun g => P g ≠ k) with hC
  set B : Finset (Fin m) := A.filter (fun g => g ∉ T) with hB
  have hmemT : ∀ g, g ∈ T ↔ s * (n - 1) ≤ (g : ℕ) ∧ (g : ℕ) ≤ s * n := fun g => by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, hX g, Finset.mem_Icc]
  -- The block has at most `s + 1` goods.
  have hTcard : T.card ≤ s + 1 := by
    have hsub : T.map Fin.valEmbedding ⊆ Finset.Icc (s * (n - 1)) (s * n) := by
      intro a ha
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 ha
      exact Finset.mem_Icc.2 ((hmemT g).1 hg)
    have h := Finset.card_le_card hsub
    rw [Finset.card_map, Nat.card_Icc] at h
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [hn', Nat.add_sub_cancel, Nat.mul_succ] at h
    omega
  have hTD : T ⊆ D := fun g hg =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hmemT g).1 hg).2⟩
  -- So the goods of `P k` among the first `s n + 1` but outside the block are at least as many
  -- as the goods of the block outside `P k`.
  have hCB : C.card ≤ B.card := by
    have h1 : C.card + (T.filter (fun g => ¬ P g ≠ k)).card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (fun g => P g ≠ k)
    have h2 : B.card + (A.filter (fun g => ¬ g ∉ T)).card = A.card :=
      Finset.card_filter_add_card_filter_not (s := A) (fun g => g ∉ T)
    have h3 : T.filter (fun g => ¬ P g ≠ k) = A.filter (fun g => ¬ g ∉ T) := by
      ext g
      simp only [Finset.mem_filter, not_not, hA]
      constructor
      · rintro ⟨hg, hgk⟩
        exact ⟨⟨hTD hg, hgk⟩, hg⟩
      · rintro ⟨⟨-, hgk⟩, hg⟩
        exact ⟨hg, hgk⟩
    rw [h3] at h1
    have hk' : s < A.card := hk
    omega
  obtain ⟨e⟩ : Nonempty (C ↪ B) := Function.Embedding.nonempty_of_card_le (by simpa using hCB)
  let φ : Fin m → Fin m := fun g => if h : g ∈ C then (e ⟨g, h⟩ : Fin m) else g
  have hφC : ∀ g (h : g ∈ C), φ g = e ⟨g, h⟩ := fun g h => by simp only [φ, dite_eq_left h]
  have hl₀ : (if k = i then j else i) ≠ k := by
    split_ifs with h
    · rw [h]
      exact hji
    · exact Ne.symm h
  have hφ : ∀ x ∈ T, P x ≠ k → φ x ∉ T ∧ P (φ x) = k ∧ v j x ≤ v j (φ x) := by
    intro x hxT hxk
    have hxC : x ∈ C := Finset.mem_filter.2 ⟨hxT, hxk⟩
    have hB' := Finset.mem_filter.1 (e ⟨x, hxC⟩).2
    have hA' := Finset.mem_filter.1 hB'.1
    rw [hφC x hxC]
    refine ⟨hB'.2, hA'.2, hord ?_⟩
    have h1 : ((e ⟨x, hxC⟩ : Fin m) : ℕ) ≤ s * n := (Finset.mem_filter.1 hA'.1).2
    have h2 : ¬ (s * (n - 1) ≤ ((e ⟨x, hxC⟩ : Fin m) : ℕ) ∧
        ((e ⟨x, hxC⟩ : Fin m) : ℕ) ≤ s * n) := fun h => hB'.2 ((hmemT _).2 h)
    have h3 := ((hmemT x).1 hxT).1
    rw [Fin.le_iff_val_le_val]
    omega
  have hinj : Set.InjOn φ {x | x ∈ T ∧ P x ≠ k} := by
    intro x hx y hy hxy
    have hxC : x ∈ C := Finset.mem_filter.2 hx
    have hyC : y ∈ C := Finset.mem_filter.2 hy
    rw [hφC x hxC, hφC y hyC] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  obtain ⟨Q, hQk, hQ⟩ := exists_forall_le_sum_filter_of_injOn (v j) hv P
    (t := maximinShare v j) (fun l => hP l) T k _ hl₀ φ hφ hinj
  -- Relabel the parts other than `k` by the agents other than `i`.
  set S := Finset.univ.erase i with hS
  have hSmem : ∀ a : ι, a ∈ S ↔ a ≠ i := fun a => by simp [hS]
  let σ := Equiv.swap i k
  have hσ : ∀ g, σ (Q g) ≠ i := fun g h => hQk g (by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h)
  let P' : {g // X g ∈ S} → S := fun g => ⟨σ (Q g.1), (hSmem _).2 (hσ g.1)⟩
  refine le_restrictedMaximinShare_of_forall_le v X S ⟨j, _⟩ P' fun a => ?_
  have hal : σ a.1 ≠ k := fun h => by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact (hSmem a.1).1 a.2 h
  have hb : bundle P' a = Finset.univ.filter (fun g' : {g // X g ∈ S} => Q g'.1 = σ a.1) := by
    ext g'
    simp only [mem_bundle_iff', Finset.mem_filter, Finset.mem_univ, true_and, P',
      Subtype.ext_iff, σ, Equiv.swap_apply_eq_iff]
  calc maximinShare v j ≤ ∑ g ∈ (bundle Q (σ a.1)).filter (fun g => g ∉ T), v j g :=
        hQ _ hal
    _ = bundleValue (fun (k : S) (g : {g // X g ∈ S}) => v k g) ⟨j, _⟩ (bundle P' a) := by
        rw [bundleValue, hb, sum_filter_subtype (fun g => X g ∈ S) (fun g => Q g = σ a.1) (v j)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_filter, mem_bundle_iff', hT, Finset.mem_univ, true_and, hSmem]

-- If no agent other than `i` has a smaller maximin share when `i` leaves with its bundle, then an
-- allocation that gives `i` at least `α ≥ 0` times its maximin share, and every other agent at
-- least `α` times its maximin share restricted to the agents other than `i`, is `α`-MMS.
theorem forall_mul_maximinShare_le_value_of_le_restrictedMaximinShare [Nonempty ι] {γ : Type*}
    [Fintype γ] [DecidableEq γ] (v : ι → γ → ℝ) (X : γ → ι) (i : ι)
    (hred : ∀ j (hji : j ≠ i), maximinShare v j ≤ restrictedMaximinShare v X
      (Finset.univ.erase i) ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩)
    {α : ℝ} (hα : 0 ≤ α) (hi : α * maximinShare v i ≤ value v X i)
    (hX : ∀ j (hji : j ≠ i), α * restrictedMaximinShare v X (Finset.univ.erase i)
      ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩ ≤ value v X j) :
    ∀ j, α * maximinShare v j ≤ value v X j := by
  intro j
  by_cases hji : j = i
  · rw [hji]
    exact hi
  · exact (mul_le_mul_of_nonneg_left (hred j hji) hα).trans (hX j hji)

/-- **Valid reductions for the maximin share.** Let $N$ be a finite set of $n$ agents and let the
goods be $g_1, \dots, g_m$. Let each agent $k$ value each good $g$ at $v_k(g) \ge 0$ and each
bundle $B$ of goods at $v_k(B) = \sum_{g \in B} v_k(g)$, with
$v_k(g_1) \ge v_k(g_2) \ge \dots \ge v_k(g_m)$ for every agent $k$ (an ordered instance). Agent
$k$'s maximin share $\mu_k$ is the maximum, over the partitions of the goods into $n$ bundles, some
of which may be empty, of the smallest value $v_k(B)$ of a bundle $B$ of the partition. Let $X$ be
an allocation that gives agent $i$ the bundle

* $S = \{g_1\}$, where $m \ge 1$, or
* $S = \{g_n, g_{n+1}\}$, where $m \ge n + 1$, or
* $S = \{g_{2n-1}, g_{2n}, g_{2n+1}\}$, where $m \ge 2n + 1$,

and gives each agent $j$ the bundle $X_j$. For each agent $j \ne i$, let $\mu_j'$ be the maximin
share of $j$ for the goods outside $S$ and the $n - 1$ agents other than $i$: the maximum, over
the partitions of the goods outside $S$ into $n - 1$ bundles, some of which may be empty, of the
smallest value to $j$ of a bundle. Then:

1. $\mu_j \le \mu_j'$ for every agent $j \ne i$;
2. for every $\alpha \ge 0$, if $v_i(S) \ge \alpha \mu_i$ and $v_j(X_j) \ge \alpha \mu_j'$ for every
   agent $j \ne i$, then $v_k(X_k) \ge \alpha \mu_k$ for every agent $k$: $X$ is $\alpha$-MMS.

In the statement the goods are indexed from $0$, the good $g_r$ having index $r - 1$.

Source's version: Garg and Taki prove part 1 for an ordered instance in which every agent's
maximin share is normalized to $1$ (Section 3, p. 5), in Lemma 4, which also assumes
$v_i(S) \ge 3/4$; part 2 is their remark after Definition 1 that an $\alpha$-MMS allocation of the
reduced instance gives one of the original instance, for $\alpha \in (0, 1)$. Here the maximin
shares are not normalized, and part 2 holds for every $\alpha \ge 0$.

Source: J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
Intelligence 300 (2021), 103547; numbering of arXiv:1903.00029v2 (the version read):
Section 2.1.3, Definition 1, and Section 3.1, Lemma 4 with its proof, for the bundles $S_1$, $S_2$
and $S_3$. For $S = \{g_1\}$ also M. Ghodsi, M. HajiAghayi, M. Seddighin, S. Seddighin and H. Yami,
*Fair allocation of indivisible goods: improvements and generalizations*, EC 2018; numbering of
arXiv:1704.00222v3 (the version read): the proof of Lemma 3.1 (Appendix B); and U. Feige,
A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*, WINE 2021;
numbering of arXiv:2104.04977v2 (the version read): Proposition 9. -/
theorem maximinShare_le_restrictedMaximinShare_and_alphaMMS [Nonempty ι] {m : ℕ}
    (v : ι → Fin m → ℝ) (hv : ∀ k g, 0 ≤ v k g) (hord : ∀ k, Antitone (v k))
    (X : Fin m → ι) (i : ι)
    (hX : (0 < m ∧ ∀ g : Fin m, X g = i ↔ (g : ℕ) = 0) ∨
      (Fintype.card ι < m ∧ ∀ g : Fin m, X g = i ↔
        (g : ℕ) = Fintype.card ι - 1 ∨ (g : ℕ) = Fintype.card ι) ∨
      (2 * Fintype.card ι < m ∧ ∀ g : Fin m, X g = i ↔ (g : ℕ) = 2 * Fintype.card ι - 2 ∨
        (g : ℕ) = 2 * Fintype.card ι - 1 ∨ (g : ℕ) = 2 * Fintype.card ι)) :
    (∀ j (hji : j ≠ i), maximinShare v j ≤ restrictedMaximinShare v X (Finset.univ.erase i)
        ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩) ∧
      ∀ α : ℝ, 0 ≤ α → α * maximinShare v i ≤ value v X i →
        (∀ j (hji : j ≠ i), α * restrictedMaximinShare v X (Finset.univ.erase i)
          ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩ ≤ value v X j) →
        ∀ k, α * maximinShare v k ≤ value v X k := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h1 : ∀ j (hji : j ≠ i), maximinShare v j ≤ restrictedMaximinShare v X
      (Finset.univ.erase i) ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩ := by
    intro j hji
    rcases hX with ⟨hm, hX⟩ | ⟨hm, hX⟩ | ⟨hm, hX⟩
    · exact maximinShare_le_restrictedMaximinShare_of_mem_Icc_iff v X hji (hv j) (hord j) 0
        (by simpa using hm) fun g => by rw [hX g, Finset.mem_Icc]; omega
    · exact maximinShare_le_restrictedMaximinShare_of_mem_Icc_iff v X hji (hv j) (hord j) 1
        (by simpa using hm) fun g => by rw [hX g, Finset.mem_Icc]; omega
    · exact maximinShare_le_restrictedMaximinShare_of_mem_Icc_iff v X hji (hv j) (hord j) 2
        hm fun g => by rw [hX g, Finset.mem_Icc]; omega
  exact ⟨h1, fun α hα hi hXj =>
    forall_mul_maximinShare_le_value_of_le_restrictedMaximinShare v X i h1 hα hi hXj⟩

end Reductions

end MathlibExt.GameTheory.FairDivision.Indivisible
