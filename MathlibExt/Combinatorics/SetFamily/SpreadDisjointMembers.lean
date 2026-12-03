/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFamily.RelativeSpread
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spread families contain many pairwise disjoint members

A nonzero multiset `F` of nonempty sets, each with at most `ℓ` elements, that is relatively
`κ`-spread (`SetFamily.IsRelSpread`) with `κ ≥ 64 r (⌊log₂ ℓ⌋ + 1)` has `r` pairwise disjoint
members (`SetFamily.exists_pairwiseDisjoint_of_isRelSpread`). This is the step of the improved
sunflower bounds that finds the petals inside a spread link.

## Proof

Colour the ground set uniformly with `2 r` classes, each split into `m = ⌊log₂ ℓ⌋ + 1` pieces
`W₀, …, W_{m-1}`. Within one class, every member `S` carries a fragment, at first `S` itself; in
round `i` the fragment of `S` becomes the smallest set `F(S') \ Wᵢ` over the members `S'` whose
fragment lies in `F(S) ∪ Wᵢ` (Rao's `χ(x, W)`), and `S` survives if this has at most `ℓ / 2^(i+1)`
elements. A survivor after round `m - 1` has an empty fragment, so some member lies in the class.

A member that drops out in round `i` with a fragment `T` of size `t` is recovered from the
colouring recoloured to `Wᵢ` on `T`, a `t`-subset of the fragment of a survivor contained in the
enlarged piece, a member containing `T`, and the old colours on `T`. Since the fragments in round
`i` have at most `ℓ / 2^i < 2 t` elements, and at most `κ^(-t) |F|` members contain `T`, at most a
fraction `(8 r m / κ)^t` of the pairs (colouring, member) drop out this way. Summed over `t`, a
class fails for at most a quarter of the colourings, so some colouring has `r` classes that each
contain a member; these members are pairwise disjoint.

## References

* R. Alweiss, S. Lovett, K. Wu and J. Zhang, *Improved bounds for the sunflower lemma*, Ann. of
  Math. 194 (2021), arXiv:1908.08483v3, Lemma 1.6 (disjoint members from colour classes) and
  Definition 1.10 (spread families).
* A. Rao, *Coding for sunflowers*, Discrete Analysis 2020:2, arXiv:1909.04774v2, Definition 3
  (the fragment `χ`) and Lemma 4 (a random set contains a member of a spread family).
* T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete Math. 344 (2021) 112367,
  arXiv:2009.09327v2, Lemma 2 (`2 r` classes and averaging instead of a union bound).
-/

open Finset

namespace SetFamily

section Rounds

variable {α ι : Type*} [DecidableEq α]

/-- One round of fragment shrinking. -/
private noncomputable def frag (G : Finset ι) (F : ι → Finset α) (V : Finset α) (s : ι) :
    Finset α :=
  if h : ((G.filter fun s' => F s' ⊆ F s ∪ V).image fun s' => F s' \ V).Nonempty then
    Classical.choose (Finset.exists_min_image _ Finset.card h)
  else F s \ V

private lemma frag_spec {G : Finset ι} {F : ι → Finset α} {V : Finset α} {s : ι} (hs : s ∈ G) :
    (∃ s' ∈ G, F s' ⊆ F s ∪ V ∧ frag G F V s = F s' \ V) ∧
      ∀ s'' ∈ G, F s'' ⊆ F s ∪ V → #(frag G F V s) ≤ #(F s'' \ V) := by
  have hne : ((G.filter fun s' => F s' ⊆ F s ∪ V).image fun s' => F s' \ V).Nonempty :=
    ⟨F s \ V, mem_image.2 ⟨s, mem_filter.2 ⟨hs, subset_union_left⟩, rfl⟩⟩
  simp only [frag, hne, ↓reduceDIte]
  obtain ⟨hmem, hmin⟩ := Classical.choose_spec (Finset.exists_min_image _ Finset.card hne)
  refine ⟨?_, fun s'' hs'' hsub => hmin _ (mem_image.2 ⟨s'', mem_filter.2 ⟨hs'', hsub⟩, rfl⟩)⟩
  obtain ⟨s', hs', heq⟩ := mem_image.1 hmem
  exact ⟨s', (mem_filter.1 hs').1, (mem_filter.1 hs').2, heq.symm⟩

variable [Fintype ι]

/-- The survivors and fragments after `i` rounds, the `k`-th round using the set `W k`. -/
private noncomputable def stage (f : ι → Finset α) (ℓ : ℕ) (W : ℕ → Finset α) :
    ℕ → Finset ι × (ι → Finset α)
  | 0 => (univ, f)
  | i + 1 =>
    ((stage f ℓ W i).1.filter fun s =>
        #(frag (stage f ℓ W i).1 (stage f ℓ W i).2 (W i) s) ≤ ℓ / 2 ^ (i + 1),
      frag (stage f ℓ W i).1 (stage f ℓ W i).2 (W i))

variable (f : ι → Finset α) (ℓ : ℕ)

private lemma stage_congr {W W' : ℕ → Finset α} :
    ∀ i, (∀ k < i, W k = W' k) → stage f ℓ W i = stage f ℓ W' i
  | 0, _ => rfl
  | i + 1, h => by
    have := stage_congr i fun k hk => h k (by omega)
    simp only [stage, this, h i (by omega)]

private lemma stage_fst_succ_subset (W : ℕ → Finset α) (i : ℕ) :
    (stage f ℓ W (i + 1)).1 ⊆ (stage f ℓ W i).1 := filter_subset _ _

private lemma stage_inv (hℓ : ∀ s, #(f s) ≤ ℓ) (W : ℕ → Finset α) :
    ∀ i, ∀ s ∈ (stage f ℓ W i).1, #((stage f ℓ W i).2 s) ≤ ℓ / 2 ^ i ∧
      (stage f ℓ W i).2 s ⊆ f s ∧ (∀ k < i, Disjoint ((stage f ℓ W i).2 s) (W k)) ∧
      ∃ s', f s' \ (range i).biUnion W ⊆ (stage f ℓ W i).2 s
  | 0, s, _ => ⟨by simpa [stage] using hℓ s, subset_rfl, fun _ hk => absurd hk (Nat.not_lt_zero _),
      s, by simp [stage]⟩
  | i + 1, s, hs => by
    have hsi : s ∈ (stage f ℓ W i).1 := stage_fst_succ_subset f ℓ W i hs
    obtain ⟨-, hcard⟩ := mem_filter.1 hs
    obtain ⟨⟨s', hs', hsub, heq⟩, -⟩ := frag_spec (V := W i) hsi
    obtain ⟨-, hfs, hdisj, -⟩ := stage_inv hℓ W i s hsi
    obtain ⟨-, -, -, t, ht⟩ := stage_inv hℓ W i s' hs'
    have hfrag : frag (stage f ℓ W i).1 (stage f ℓ W i).2 (W i) s ⊆ (stage f ℓ W i).2 s := by
      rw [heq]
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      rcases mem_union.1 (hsub hx1) with h | h
      · exact h
      · exact absurd h hx2
    refine ⟨hcard, hfrag.trans hfs, fun k hk => ?_, t, ?_⟩
    · change Disjoint (frag _ _ (W i) s) (W k)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact (hdisj k hk).mono_left hfrag
      · rw [heq]; exact sdiff_disjoint
    · change f t \ (range (i + 1)).biUnion W ⊆ frag _ _ (W i) s
      rw [heq, range_add_one, biUnion_insert]
      intro x hx
      simp only [mem_sdiff, mem_union, not_or] at hx
      exact mem_sdiff.2 ⟨ht (mem_sdiff.2 ⟨hx.1, hx.2.2⟩), hx.2.1⟩

private lemma card_frag_le (hℓ : ∀ s, #(f s) ≤ ℓ) (W : ℕ → Finset α) (i : ℕ) {s : ι}
    (hs : s ∈ (stage f ℓ W i).1) :
    #(frag (stage f ℓ W i).1 (stage f ℓ W i).2 (W i) s) ≤ ℓ / 2 ^ i := by
  obtain ⟨⟨s', hs', -, heq⟩, -⟩ := frag_spec (V := W i) hs
  rw [heq]
  exact (card_le_card sdiff_subset).trans (stage_inv f ℓ hℓ W i s' hs').1

/-- A member of the family that is not a survivor at stage `m` left at some round `i < m`. -/
private lemma exists_round_of_not_mem (W : ℕ → Finset α) (s : ι) :
    ∀ m, s ∉ (stage f ℓ W m).1 → ∃ i < m, s ∈ (stage f ℓ W i).1 ∧
      ℓ / 2 ^ (i + 1) < #(frag (stage f ℓ W i).1 (stage f ℓ W i).2 (W i) s)
  | 0, h => absurd (mem_univ s) h
  | m + 1, h => by
    by_cases hm : s ∈ (stage f ℓ W m).1
    · refine ⟨m, Nat.lt_succ_self m, hm, ?_⟩
      by_contra hle
      exact h (mem_filter.2 ⟨hm, not_lt.1 hle⟩)
    · obtain ⟨i, hi, h1, h2⟩ := exists_round_of_not_mem W s m hm
      exact ⟨i, by omega, h1, h2⟩

end Rounds

section Colourings

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {R m : ℕ}

/-- The points of colour `(j, i)`. -/
private def piece (c : α → Fin R × Fin m) (j : Fin R) (i : ℕ) : Finset α :=
  univ.filter fun x => (c x).1 = j ∧ ((c x).2 : ℕ) = i

/-- The colourings that agree with `c'` off `T`. -/
private def recol (c' : α → Fin R × Fin m) (T : Finset α) : Finset (α → Fin R × Fin m) :=
  univ.filter fun c => ∀ x ∉ T, c x = c' x

private lemma card_recol_le (c' : α → Fin R × Fin m) (T : Finset α) :
    #(recol c' T) ≤ (R * m) ^ #T := by
  have h : #(recol c' T) ≤ #(univ : Finset (T → Fin R × Fin m)) := by
    refine card_le_card_of_injOn (fun c x => c x) (fun _ _ => mem_univ _) ?_
    intro c hc d hd hcd
    funext x
    by_cases hx : x ∈ T
    · exact congrFun hcd ⟨x, hx⟩
    · rw [(mem_filter.1 hc).2 x hx, (mem_filter.1 hd).2 x hx]
  simpa [Fintype.card_fun] using h

variable (f : ι → Finset α) (ℓ : ℕ)

/-- The candidate fragments after recolouring: subsets of size `t` of the fragment of a survivor
whose fragment lies inside the `i`-th piece of class `j`. -/
private noncomputable def tset (j : Fin R) (i t : ℕ) (c : α → Fin R × Fin m) : Finset (Finset α) :=
  if h : ((stage f ℓ (piece c j) i).1.filter fun s =>
      (stage f ℓ (piece c j) i).2 s ⊆ piece c j i).Nonempty then
    powersetCard t ((stage f ℓ (piece c j) i).2 h.choose)
  else ∅

omit [DecidableEq ι] in
private lemma card_of_mem_tset {j : Fin R} {i t : ℕ} {c : α → Fin R × Fin m} {T : Finset α}
    (hT : T ∈ tset f ℓ j i t c) : #T = t := by
  unfold tset at hT
  split_ifs at hT with h
  · exact (mem_powersetCard.1 hT).2
  · simp at hT

omit [DecidableEq ι] in
private lemma mem_tset {j : Fin R} {i t : ℕ} {c : α → Fin R × Fin m} {T : Finset α}
    (hE : ((stage f ℓ (piece c j) i).1.filter fun s =>
      (stage f ℓ (piece c j) i).2 s ⊆ piece c j i).Nonempty)
    (hT : ∀ s ∈ (stage f ℓ (piece c j) i).1, (stage f ℓ (piece c j) i).2 s ⊆ piece c j i →
      T ⊆ (stage f ℓ (piece c j) i).2 s) (ht : #T = t) : T ∈ tset f ℓ j i t c := by
  have hc := mem_filter.1 hE.choose_spec
  simp only [tset, hE, ↓reduceDIte, mem_powersetCard]
  exact ⟨hT _ hc.1 hc.2, ht⟩

omit [DecidableEq ι] in
private lemma card_tset_le (hℓ : ∀ s, #(f s) ≤ ℓ) (j : Fin R) (i t : ℕ) (c : α → Fin R × Fin m) :
    #(tset f ℓ j i t c) ≤ 2 ^ (ℓ / 2 ^ i) := by
  unfold tset
  split_ifs with h
  · rw [card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos
      (stage_inv f ℓ hℓ _ i _ (mem_filter.1 h.choose_spec).1).1)
  · simp

/-- The pairs (colouring, member) whose member survives round `i` of class `j` and keeps a
fragment of size `t` after it. -/
private noncomputable def bad (j : Fin R) (i t : ℕ) : Finset ((α → Fin R × Fin m) × ι) :=
  univ.filter fun p => p.2 ∈ (stage f ℓ (piece p.1 j) i).1 ∧
    #(frag (stage f ℓ (piece p.1 j) i).1 (stage f ℓ (piece p.1 j) i).2 (piece p.1 j i) p.2) = t

/-- **One round.** The pairs (colouring, member) whose member survives round `i` of class `j`
and keeps a fragment of size `t > (ℓ / 2 ^ i) / 2` after it are few. -/
private lemma card_bad_le (hℓ : ∀ s, #(f s) ≤ ℓ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hspread : ∀ T : Finset α, T.Nonempty →
      (#(univ.filter fun s => T ⊆ f s) : ℝ) ≤ κ⁻¹ ^ #T * Fintype.card ι)
    (j : Fin R) {i : ℕ} (hi : i < m) {t : ℕ} (ht : ℓ / 2 ^ i < 2 * t) :
    (#(bad (m := m) f ℓ j i t) : ℝ) ≤
      ((R * m : ℕ) : ℝ) ^ Fintype.card α * (4 * (R * m : ℕ) * κ⁻¹) ^ t * Fintype.card ι := by
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  have hsub : bad (m := m) f ℓ j i t ⊆
      univ.biUnion fun c' => (tset f ℓ j i t c').biUnion fun T =>
        (univ.filter fun s => T ⊆ f s).biUnion fun s => (recol c' T).image fun c => (c, s) := by
    rintro ⟨c, s⟩ hp
    obtain ⟨hs, hcard⟩ := (mem_filter.1 hp).2
    simp only at hs hcard
    obtain ⟨⟨s', hs', hsub', heq⟩, hmin⟩ := frag_spec (V := piece c j i) hs
    obtain ⟨-, hFs, hdisj, -⟩ := stage_inv f ℓ hℓ _ i s hs
    set T := frag (stage f ℓ (piece c j) i).1 (stage f ℓ (piece c j) i).2 (piece c j i) s
      with hTdef
    have hTF : T ⊆ (stage f ℓ (piece c j) i).2 s := by
      rw [heq]
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      rcases mem_union.1 (hsub' hx1) with h | h
      · exact h
      · exact absurd h hx2
    let c' : α → Fin R × Fin m := fun x => if x ∈ T then (j, ⟨i, hi⟩) else c x
    have hpieces : ∀ k < i, piece c' j k = piece c j k := by
      intro k hk
      ext x
      by_cases hx : x ∈ T
      · have h1 : x ∉ piece c j k := fun h => disjoint_left.1 (hdisj k hk) (hTF hx) h
        simp only [piece, mem_filter, mem_univ, true_and, c', hx, ↓reduceIte] at h1 ⊢
        exact iff_of_false (fun h => by omega) h1
      · simp [piece, c', hx]
    have hst : stage f ℓ (piece c' j) i = stage f ℓ (piece c j) i :=
      stage_congr f ℓ i hpieces
    have hpi : piece c' j i = piece c j i ∪ T := by
      ext x
      by_cases hx : x ∈ T <;> simp [piece, c', hx]
    have hE : ((stage f ℓ (piece c' j) i).1.filter fun s =>
        (stage f ℓ (piece c' j) i).2 s ⊆ piece c' j i).Nonempty := by
      refine ⟨s', mem_filter.2 ⟨by rw [hst]; exact hs', ?_⟩⟩
      rw [hst, hpi]
      intro x hx
      by_cases hxW : x ∈ piece c j i
      · exact mem_union_left _ hxW
      · exact mem_union_right _ (by rw [heq]; exact mem_sdiff.2 ⟨hx, hxW⟩)
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_image]
    refine ⟨c', T, mem_tset f ℓ hE ?_ hcard, s, hTF.trans hFs, c,
      mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩, rfl⟩
    · intro s0 hs0 hs0W
      rw [hst] at hs0 hs0W ⊢
      rw [hpi] at hs0W
      have hle := hmin s0 hs0 (hs0W.trans (union_subset_union_right hTF |>.trans
        (by rw [union_comm])))
      have hsd : (stage f ℓ (piece c j) i).2 s0 \ piece c j i ⊆ T := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        rcases mem_union.1 (hs0W hx1) with h | h
        · exact absurd h hx2
        · exact h
      have := eq_of_subset_of_card_le hsd hle
      rw [← this]
      exact sdiff_subset
    · simp [c', hx]
  have h1 : #(bad (m := m) f ℓ j i t) ≤ ∑ c' : α → Fin R × Fin m, ∑ T ∈ tset f ℓ j i t c',
        #(univ.filter fun s => T ⊆ f s) * (R * m) ^ t := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun c' _ => ?_))
    refine card_biUnion_le.trans (sum_le_sum fun T hT => ?_)
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun s _ => card_image_le.trans
      ((card_recol_le _ _).trans (by rw [card_of_mem_tset f ℓ hT]))
  have h2 : (#(bad (m := m) f ℓ j i t) : ℝ) ≤ ∑ c' : α → Fin R × Fin m, ∑ T ∈ tset f ℓ j i t c',
        κ⁻¹ ^ t * Fintype.card ι * ((R * m : ℕ) : ℝ) ^ t := by
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    gcongr with c' _ T hT
    have hTt := card_of_mem_tset f ℓ hT
    have hTne : T.Nonempty := by rw [← card_pos, hTt]; exact ht1
    simpa [hTt] using hspread T hTne
  refine h2.trans ?_
  simp only [sum_const, nsmul_eq_mul, Nat.cast_mul]
  have h4 : ∀ c' : α → Fin R × Fin m, (#(tset f ℓ j i t c') : ℝ) ≤ 4 ^ t := by
    intro c'
    have h := card_tset_le f ℓ hℓ j i t c'
    have h' : 2 ^ (ℓ / 2 ^ i) ≤ 4 ^ t := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast h.trans h'
  calc ∑ c' : α → Fin R × Fin m, (#(tset f ℓ j i t c') : ℝ) *
          (κ⁻¹ ^ t * Fintype.card ι * ((R : ℝ) * m) ^ t)
      ≤ ∑ c' : α → Fin R × Fin m, (4 : ℝ) ^ t *
          (κ⁻¹ ^ t * Fintype.card ι * ((R : ℝ) * m) ^ t) := by
        gcongr with c' _
        exact h4 c'
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma sum_range_sum_Ioc {M : Type*} [AddCommMonoid M] (g : ℕ → M) (L : ℕ → ℕ)
    (hL : Antitone L) : ∀ n, ∑ i ∈ range n, ∑ t ∈ Ioc (L (i + 1)) (L i), g t =
      ∑ t ∈ Ioc (L n) (L 0), g t
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, sum_range_sum_Ioc g L hL n, add_comm,
      sum_Ioc_consecutive _ (hL n.le_succ) (hL (Nat.zero_le n))]

private lemma sum_Ioc_pow_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (n : ℕ) :
    ∑ t ∈ Ioc 0 n, y ^ t ≤ 2 * y := by
  rw [show Ioc 0 n = Ico 1 (n + 1) by ext; simp; omega]
  refine (geom_sum_Ico_le_of_lt_one hy0 (by linarith)).trans ?_
  rw [pow_one, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Failure of one class.** Few colourings leave no survivor in class `j` after `m` rounds. -/
private lemma card_fail_le [Nonempty ι] (hℓ : ∀ s, #(f s) ≤ ℓ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hspread : ∀ T : Finset α, T.Nonempty →
      (#(univ.filter fun s => T ⊆ f s) : ℝ) ≤ κ⁻¹ ^ #T * Fintype.card ι)
    (hm : ℓ < 2 ^ m) (hy : 4 * (R * m : ℕ) * κ⁻¹ ≤ 1 / 2) (j : Fin R) :
    (#(univ.filter fun c : α → Fin R × Fin m => (stage f ℓ (piece c j) m).1 = ∅) : ℝ) ≤
      2 * (4 * (R * m : ℕ) * κ⁻¹) * ((R * m : ℕ) : ℝ) ^ Fintype.card α := by
  have hy0 : (0 : ℝ) ≤ 4 * (R * m : ℕ) * κ⁻¹ := by positivity
  have hcover : (univ.filter fun c : α → Fin R × Fin m => (stage f ℓ (piece c j) m).1 = ∅) ×ˢ
      (univ : Finset ι) ⊆ (range m).biUnion fun i =>
        (Ioc (ℓ / 2 ^ (i + 1)) (ℓ / 2 ^ i)).biUnion fun t => bad (m := m) f ℓ j i t := by
    rintro ⟨c, s⟩ hp
    obtain ⟨hc, -⟩ := mem_product.1 hp
    have hns : s ∉ (stage f ℓ (piece c j) m).1 := by
      rw [(mem_filter.1 hc).2]; exact notMem_empty s
    obtain ⟨i, hi, hs, hlt⟩ := exists_round_of_not_mem f ℓ _ s m hns
    simp only [mem_biUnion, mem_range, mem_Ioc]
    exact ⟨i, hi, _, ⟨hlt, card_frag_le f ℓ hℓ _ i hs⟩, by simp [bad, hs]⟩
  have hcard := card_le_card hcover
  rw [card_product, card_univ] at hcard
  have hsum : (#(univ.filter fun c : α → Fin R × Fin m => (stage f ℓ (piece c j) m).1 = ∅) : ℝ) *
      Fintype.card ι ≤ ∑ i ∈ range m, ∑ t ∈ Ioc (ℓ / 2 ^ (i + 1)) (ℓ / 2 ^ i),
        ((R * m : ℕ) : ℝ) ^ Fintype.card α * (4 * (R * m : ℕ) * κ⁻¹) ^ t * Fintype.card ι := by
    have h1 := (Nat.cast_le (α := ℝ)).2 (hcard.trans (card_biUnion_le.trans
      (sum_le_sum fun i _ => card_biUnion_le)))
    push_cast at h1
    refine h1.trans (sum_le_sum fun i hi => sum_le_sum fun t ht => ?_)
    obtain ⟨ht1, -⟩ := mem_Ioc.1 ht
    have h2 : ℓ / 2 ^ i < 2 * t := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at ht1
      omega
    exact_mod_cast card_bad_le f ℓ hℓ hκ hspread j (mem_range.1 hi) h2
  rw [sum_range_sum_Ioc (fun t => ((R * m : ℕ) : ℝ) ^ Fintype.card α *
    (4 * (R * m : ℕ) * κ⁻¹) ^ t * Fintype.card ι)
    (fun i => ℓ / 2 ^ i) (fun a b hab => Nat.div_le_div_left (Nat.pow_le_pow_right two_pos hab)
      (by positivity)) m] at hsum
  simp only [Nat.div_eq_of_lt hm, pow_zero, Nat.div_one] at hsum
  rw [← sum_mul, ← mul_sum] at hsum
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h3 := le_of_mul_le_mul_right hsum hι
  calc _ ≤ ((R * m : ℕ) : ℝ) ^ Fintype.card α * ∑ t ∈ Ioc 0 ℓ, (4 * (R * m : ℕ) * κ⁻¹) ^ t := h3
    _ ≤ ((R * m : ℕ) : ℝ) ^ Fintype.card α * (2 * (4 * (R * m : ℕ) * κ⁻¹)) := by
        gcongr; exact sum_Ioc_pow_le hy0 hy ℓ
    _ = _ := by ring

omit [DecidableEq ι] in
/-- If class `j` has a survivor after `m ≥ ⌊log₂ ℓ⌋ + 1` rounds, some member is coloured in
class `j` throughout. -/
private lemma exists_mem_class (hℓ : ∀ s, #(f s) ≤ ℓ) (hm : ℓ < 2 ^ m)
    (c : α → Fin R × Fin m) (j : Fin R) (h : (stage f ℓ (piece c j) m).1 ≠ ∅) :
    ∃ s, ∀ x ∈ f s, (c x).1 = j := by
  obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 h
  obtain ⟨hcard, -, -, s', hs'⟩ := stage_inv f ℓ hℓ _ m s hs
  rw [Nat.div_eq_of_lt hm, Nat.le_zero, card_eq_zero] at hcard
  rw [hcard, subset_empty, sdiff_eq_empty_iff_subset] at hs'
  refine ⟨s', fun x hx => ?_⟩
  obtain ⟨i, -, hx⟩ := mem_biUnion.1 (hs' hx)
  exact (mem_filter.1 hx).2.1

omit [Fintype α] [DecidableEq ι] in
/-- **Core.** A nonempty indexed family of nonempty sets of size at most `ℓ`, spread with
`κ ≥ 64 r (⌊log₂ ℓ⌋ + 1)`, has `r` pairwise disjoint members. -/
private theorem exists_pairwiseDisjoint_core [Finite α] [Nonempty ι] (hne : ∀ s, (f s).Nonempty)
    (hℓ : ∀ s, #(f s) ≤ ℓ) (r : ℕ) {κ : ℝ} (hκ : 64 * r * (Nat.log 2 ℓ + 1) ≤ κ)
    (hspread : ∀ T : Finset α, T.Nonempty →
      (#(univ.filter fun s => T ⊆ f s) : ℝ) ≤ κ⁻¹ ^ #T * Fintype.card ι) :
    ∃ G : Finset (Finset α), #G = r ∧ (∀ A ∈ G, ∃ s, f s = A) ∧
      (G : Set (Finset α)).PairwiseDisjoint id := by
  classical
  have := Fintype.ofFinite α
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, by simp, by simp, by simp⟩
  set m := Nat.log 2 ℓ + 1 with hmdef
  have hm : ℓ < 2 ^ m := Nat.lt_pow_succ_log_self one_lt_two ℓ
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_pos _
  have hκpos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hκm : 64 * (r : ℝ) * m ≤ κ := by
    have : (m : ℝ) = Nat.log 2 ℓ + 1 := by rw [hmdef]; push_cast; ring
    rw [this]; exact hκ
  have hy : 4 * ((2 * r) * m : ℕ) * κ⁻¹ ≤ 1 / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hκpos]
    push_cast
    nlinarith
  set N : ℕ := 2 * r * m with hN
  have hfail : ∀ j : Fin (2 * r),
      (#(univ.filter fun c : α → Fin (2 * r) × Fin m => (stage f ℓ (piece c j) m).1 = ∅) : ℝ) ≤
        (N : ℝ) ^ Fintype.card α / 4 := by
    intro j
    refine (card_fail_le f ℓ hℓ hκpos.le hspread hm (by linarith) j).trans ?_
    have hNpos : (0 : ℝ) ≤ (N : ℝ) ^ Fintype.card α := by positivity
    nlinarith
  -- double counting the surviving classes over all colourings
  have hcount : ∑ c : α → Fin (2 * r) × Fin m,
      (#(univ.filter fun j : Fin (2 * r) => (stage f ℓ (piece c j) m).1 ≠ ∅) : ℝ) =
      ∑ j : Fin (2 * r), ((N : ℝ) ^ Fintype.card α -
        #(univ.filter fun c : α → Fin (2 * r) × Fin m => (stage f ℓ (piece c j) m).1 = ∅)) := by
    have h1 : ∑ c : α → Fin (2 * r) × Fin m,
        #(univ.filter fun j : Fin (2 * r) => (stage f ℓ (piece c j) m).1 ≠ ∅) =
        ∑ j : Fin (2 * r), #(univ.filter fun c : α → Fin (2 * r) × Fin m =>
          (stage f ℓ (piece c j) m).1 ≠ ∅) := by
      simp only [card_filter]
      exact sum_comm
    rw [← Nat.cast_sum, h1, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (α → Fin (2 * r) × Fin m)))
      (fun c => (stage f ℓ (piece c j) m).1 = ∅)
    rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
    rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add, h2, hN]
    push_cast
    ring
  have hNpos : (0 : ℝ) < (N : ℝ) ^ Fintype.card α := by
    have : 0 < N := by rw [hN]; positivity
    positivity
  have hlt : ∑ _c : α → Fin (2 * r) × Fin m, ((r : ℝ) - 1) <
      ∑ c : α → Fin (2 * r) × Fin m,
        (#(univ.filter fun j : Fin (2 * r) => (stage f ℓ (piece c j) m).1 ≠ ∅) : ℝ) := by
    rw [hcount]
    calc ∑ _c : α → Fin (2 * r) × Fin m, ((r : ℝ) - 1)
        = (N : ℝ) ^ Fintype.card α * ((r : ℝ) - 1) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, hN]
          push_cast; ring
      _ < ∑ _j : Fin (2 * r), (N : ℝ) ^ Fintype.card α * (3 / 4) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          nlinarith
      _ ≤ _ := sum_le_sum fun j _ => by linarith [hfail j]
  obtain ⟨c, -, hc⟩ := exists_lt_of_sum_lt hlt
  have hcr : r ≤ #(univ.filter fun j : Fin (2 * r) => (stage f ℓ (piece c j) m).1 ≠ ∅) := by
    have h : (r : ℝ) < #(univ.filter fun j : Fin (2 * r) => (stage f ℓ (piece c j) m).1 ≠ ∅) + 1 :=
      by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h)
  obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq hcr
  have hsel : ∀ j ∈ J, ∃ s, ∀ x ∈ f s, (c x).1 = j := fun j hj =>
    exists_mem_class f ℓ hℓ hm c j (mem_filter.1 (hJsub hj)).2
  choose! sel hsel using hsel
  refine ⟨J.image fun j => f (sel j), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, hJcard]
    intro j1 hj1 j2 hj2 h
    obtain ⟨x, hx⟩ := hne (sel j1)
    have h2 : x ∈ f (sel j2) := by
      have h' : f (sel j1) = f (sel j2) := h
      rwa [← h']
    rw [← hsel j1 hj1 x hx, hsel j2 hj2 x h2]
  · intro A hA
    obtain ⟨j, -, rfl⟩ := mem_image.1 hA
    exact ⟨sel j, rfl⟩
  · intro A hA B hB hAB
    obtain ⟨j1, hj1, rfl⟩ := mem_image.1 (mem_coe.1 hA)
    obtain ⟨j2, hj2, rfl⟩ := mem_image.1 (mem_coe.1 hB)
    refine disjoint_left.2 fun x hx1 hx2 => hAB ?_
    have : j1 = j2 := (hsel j1 hj1 x hx1).symm.trans (hsel j2 hj2 x hx2)
    rw [this]

end Colourings

/-- **Spread families contain many pairwise disjoint members.** Let `α` be a finite type,
`r` and `ℓ` natural numbers and `κ > 1` a real number with `κ ≥ 64 r (⌊log₂ ℓ⌋ + 1)`. Let `F` be a
nonzero multiset of nonempty finite subsets of `α`, each with at most `ℓ` elements, that is
relatively `κ`-spread: for every finite `S`, at most `κ ^ (-|S|) |F|` occurrences of `F` contain
`S`. Then `F` has `r` members that are pairwise disjoint (and so distinct).

Alweiss, Lovett, Wu and Zhang (*Improved bounds for the sunflower lemma*, Ann. of Math. 194
(2021)) derive such a statement from their Lemma 1.6 and Theorem 2.5; this form, with `κ` of order
`r log ℓ`, is that of Bell, Chueluecha and Warnke (*Note on sunflowers*, Discrete Math. 344
(2021), Lemma 2), here for relative spreadness and sets of size at most `ℓ`. -/
public theorem exists_pairwiseDisjoint_of_isRelSpread {α : Type*} [Finite α]
    {F : Multiset (Finset α)} {κ : Set.Ioi (1 : ℝ)} {r ℓ : ℕ} (hF : F ≠ 0)
    (hne : ∀ A ∈ F, A.Nonempty) (hℓ : ∀ A ∈ F, #A ≤ ℓ) (hspread : IsRelSpread F κ)
    (hκ : 64 * r * (Nat.log 2 ℓ + 1) ≤ (κ : ℝ)) :
    ∃ G : Finset (Finset α), #G = r ∧ (∀ A ∈ G, A ∈ F) ∧
      (G : Set (Finset α)).PairwiseDisjoint id := by
  classical
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hF
  have : Nonempty F := ⟨⟨a, ⟨0, Multiset.count_pos.2 ha⟩⟩⟩
  have hmap := Multiset.map_univ_coe F
  have hcount : ∀ T : Finset α, (#(univ.filter fun x : F => T ⊆ x.fst) : ℝ) =
      F.countP (T ⊆ ·) := by
    intro T
    conv_rhs => rw [← hmap]
    rw [Multiset.countP_map]
    rfl
  obtain ⟨G, hG, hmem, hdisj⟩ := exists_pairwiseDisjoint_core (fun x : F => x.fst) ℓ
    (fun x => hne _ (Multiset.coe_mem)) (fun x => hℓ _ (Multiset.coe_mem)) r hκ (by
      intro T _
      rw [hcount, Multiset.card_coe]
      convert hspread T)
  exact ⟨G, hG, fun A hA => by obtain ⟨x, rfl⟩ := hmem A hA; exact Multiset.coe_mem, hdisj⟩

end SetFamily
