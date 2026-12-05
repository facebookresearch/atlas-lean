/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WellFounded

/-!
# The position of zero in permutations avoiding 321 and 4123

For a permutation of length `n` with zero at position `j` and `j + 1 < n`, the avoiders
are classified by the one omitted value from `1, ..., j + 1` and the relative order of
all values after zero. The initial segment before zero is increasing.

## References

* Juan B. Gil, Felix H. Xu, and William Y. Zhu, *Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
  Permutations*, INTEGERS 25 (2025), Article A79, pp. 1–19, Proposition 2 (p. 4),
  https://math.colgate.edu/~integers/z79/z79.pdf. This formalizes the counting clause, not
  the generating-function clause. The split at zero and suffix standardization parallel
  `card_avoid_231_3124_pos_zero` in `MathlibExt.Combinatorics.Enumerative.Avoid2313124`;
  the value sets of the prefix and suffix differ for the two classes.
-/

namespace MathlibExt.Combinatorics.Enumerative.Avoid3214123PositionZero

open OddFibonacciWanted

private abbrev Avoids {n : ℕ} (σ : Equiv.Perm (Fin n)) :=
  ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123
private abbrev before {m : ℕ} (s : ℕ) (i : Fin m) : Fin (m + 1 + s) := i.castSucc.castAdd s
private abbrev after (m : ℕ) {s : ℕ} (i : Fin s) : Fin (m + 1 + s) := i.natAdd (m + 1)

private def prefixValue {m : ℕ} (s : ℕ) [NeZero s] (t : Fin (m + 1))
    (i : Fin m) : Fin (m + 1 + s) :=
  ⟨(t.succAbove i).val + 1, by have := (t.succAbove i).isLt; have := NeZero.ne s; omega⟩

private def suffixValue {m s : ℕ} (t : Fin (m + 1)) (i : Fin s) : Fin (m + 1 + s) :=
  ⟨if i.val = 0 then t.val + 1 else m + 1 + i.val, by split <;> omega⟩

private theorem prefixValue_mono {m s : ℕ} [NeZero s] (t : Fin (m + 1)) :
    StrictMono (prefixValue s t) := by
  intro i j hij
  have h : t.succAbove i < t.succAbove j := (Fin.succAboveOrderEmb t).strictMono hij
  simpa only [prefixValue, Fin.lt_def, Nat.add_lt_add_iff_right] using h

private theorem suffixValue_mono {m s : ℕ} (t : Fin (m + 1)) :
    StrictMono (suffixValue (s := s) t) := by
  intro i j hij
  simp only [suffixValue, Fin.lt_def] at *
  split_ifs <;> omega

-- The prefix, pivot, and suffix have pairwise disjoint sets of values.
private noncomputable def assemble {m s : ℕ} [NeZero s] (t : Fin (m + 1))
    (τ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (m + 1 + s)) := by
  let f : Fin (m + 1 + s) → Fin (m + 1 + s) :=
    Fin.addCases (Fin.lastCases 0 (prefixValue s t)) (suffixValue t ∘ τ)
  refine Equiv.ofBijective f (Function.Injective.bijective_of_finite ?_)
  have hcross (i : Fin m) (j : Fin s) : prefixValue s t i ≠ suffixValue t j := by
    have hne := Fin.succAbove_ne t i
    have hlt := (t.succAbove i).isLt
    simp only [ne_eq, Fin.ext_iff, prefixValue, suffixValue] at *
    split_ifs <;> omega
  have hpre (i : Fin m) : prefixValue s t i ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [prefixValue, Fin.val_zero] at hv
    omega
  have hpost (i : Fin s) : suffixValue t i ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [suffixValue, Fin.val_zero] at hv
    split_ifs at hv; omega
  have hinj : Function.Injective (Fin.lastCases 0 (prefixValue s t)) := by
    intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · rfl
    · exact (hpre _ h.symm).elim
    · exact (hpre _ h).elim
    · rw [(prefixValue_mono t).injective h]
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [f, Fin.addCases_left, Fin.addCases_right, Function.comp_apply] at h
  · rw [hinj h]
  · rename_i i j
    induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · exact (hpost _ h.symm).elim
    · exact (hcross _ _ h).elim
  · rename_i i j
    induction j using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · exact (hpost _ h).elim
    · exact (hcross _ _ h.symm).elim
  · rw [τ.injective ((suffixValue_mono t).injective h)]

@[simp] private theorem assemble_before {m s : ℕ} [NeZero s] (t : Fin (m + 1))
    (τ : Equiv.Perm (Fin s)) (i : Fin m) :
    assemble t τ (before s i) = prefixValue s t i := by simp [assemble]

@[simp] private theorem assemble_pivot {m s : ℕ} [NeZero s] (t : Fin (m + 1))
    (τ : Equiv.Perm (Fin s)) :
    assemble t τ ((Fin.last m).castAdd s) = 0 := by simp [assemble]

@[simp] private theorem assemble_after {m s : ℕ} [NeZero s] (t : Fin (m + 1))
    (τ : Equiv.Perm (Fin s)) (i : Fin s) :
    assemble t τ (after m i) = suffixValue t (τ i) := by simp [assemble]

private theorem prefix_ascending {m s : ℕ} {σ : Equiv.Perm (Fin (m + 1 + s))} (hσ : Avoids σ)
    (hz : σ ((Fin.last m).castAdd s) = 0) {a b : Fin (m + 1 + s)}
    (hab : a < b) (hb : b < (Fin.last m).castAdd s) : σ a < σ b := by
  have hpos : 0 < σ b := Fin.pos_iff_ne_zero.mpr (hz ▸ σ.injective.ne hb.ne)
  rcases (σ.injective.ne hab.ne).lt_or_gt with h | h
  · exact h
  · exact (hσ.1 ((hasPattern_pat321_iff σ).mpr ⟨a, b, _, hab, hb, hz ▸ hpos, h⟩)).elim

private theorem no_two_smaller {m s : ℕ} {σ : Equiv.Perm (Fin (m + 1 + s))} (hσ : Avoids σ)
    (hz : σ ((Fin.last m).castAdd s) = 0) {a b c : Fin (m + 1 + s)}
    (ha : a < (Fin.last m).castAdd s) (hb : (Fin.last m).castAdd s < b) (hbc : b < c)
    (hba : σ b < σ a) (hca : σ c < σ a) : False := by
  have hpos : σ ((Fin.last m).castAdd s) < σ b := by
    rw [hz]
    exact Fin.pos_iff_ne_zero.mpr (hz ▸ σ.injective.ne hb.ne.symm)
  rcases (σ.injective.ne hbc.ne).lt_or_gt with h | h
  · exact hσ.2 ((hasPattern_pat4123_iff σ).mpr ⟨a, _, b, c, ha, hb, hbc, hpos, h, hca⟩)
  · exact hσ.1 ((hasPattern_pat321_iff σ).mpr ⟨a, b, c, ha.trans hb, hbc, h, hba⟩)

-- Counting all values strictly below a prefix entry gives its value as a natural number.
private theorem prefix_bound {m s : ℕ} {σ : Equiv.Perm (Fin (m + 1 + s))} (hσ : Avoids σ)
    (hz : σ ((Fin.last m).castAdd s) = 0) {a : Fin (m + 1 + s)} (ha : a < (Fin.last m).castAdd s) :
    (σ a).val ≤ m + 1 := by
  classical
  let U := (Finset.Iio (σ a)).map σ.symm.toEmbedding
  have hU (i) : i ∈ U ↔ σ i < σ a := by
    simp only [U, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_Iio, Equiv.symm_apply_eq]
    exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  let P := (Finset.Iic ((Fin.last m).castAdd s)).erase a
  let Q := U.filter ((Fin.last m).castAdd s < ·)
  have hsub : U ⊆ P ∪ Q := by
    intro i hi
    by_cases h : i ≤ (Fin.last m).castAdd s
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun hEq => ((hU i).mp hi).ne (congrArg σ hEq), Finset.mem_Iic.mpr h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, lt_of_not_ge h⟩)
  have hP : P.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_Iic.mpr ha.le), Fin.card_Iic]
    rfl
  have hQ : Q.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi, hpi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hpj⟩ := Finset.mem_filter.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (no_two_smaller hσ hz ha hpi h ((hU i).mp hi) ((hU j).mp hj)).elim
    · exact h
    · exact (no_two_smaller hσ hz ha hpj h ((hU j).mp hj) ((hU i).mp hi)).elim
  calc
    (σ a).val = U.card := by simp [U, Fin.card_Iio]
    _ ≤ (P ∪ Q).card := Finset.card_le_card hsub
    _ ≤ P.card + Q.card := Finset.card_union_le _ _
    _ ≤ m + 1 := by omega

-- After the pivot the relabeling is strictly increasing, so only mixed patterns need exclusion.
private theorem avoids_assemble_iff {m s : ℕ} [NeZero s] (t : Fin (m + 1))
    (τ : Equiv.Perm (Fin s)) : Avoids (assemble t τ) ↔ Avoids τ := by
  let σ := assemble t τ
  have hv (i j : Fin s) : σ (after m i) < σ (after m j) ↔ τ i < τ j := by
    simp only [σ, assemble_after, (suffixValue_mono t).lt_iff_lt]
  have hpos (i j : Fin s) : after m i < after m j ↔ i < j := by simp [after]
  have suffix (i : Fin (m + 1 + s)) (hi : (Fin.last m).castAdd s < i) :
      ∃ k : Fin s, after m k = i := by
    induction i using Fin.addCases with
    | left j =>
      have hj : j.castAdd s ≤ (Fin.last m).castAdd s := Fin.le_last j
      exact ((not_lt_of_ge hj) hi).elim
    | right j => exact ⟨j, rfl⟩
  constructor
  · intro h
    change ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123 at h
    rw [hasPattern_pat321_iff, hasPattern_pat4123_iff] at h
    obtain ⟨hn₁, hn₂⟩ := h
    change ¬ HasPattern τ pat321 ∧ ¬ HasPattern τ pat4123
    rw [hasPattern_pat321_iff, hasPattern_pat4123_iff]
    exact ⟨fun ⟨a, b, c, hab, hbc, hcb, hba⟩ => hn₁
      ⟨_, _, _, (hpos a b).mpr hab, (hpos b c).mpr hbc, (hv c b).mpr hcb, (hv b a).mpr hba⟩,
      fun ⟨a, b, c, d, hab, hbc, hcd, hbc', hcd', hda⟩ => hn₂
      ⟨_, _, _, _, (hpos a b).mpr hab, (hpos b c).mpr hbc, (hpos c d).mpr hcd,
        (hv b c).mpr hbc', (hv c d).mpr hcd', (hv d a).mpr hda⟩⟩
  · intro h
    change ¬ HasPattern τ pat321 ∧ ¬ HasPattern τ pat4123 at h
    rw [hasPattern_pat321_iff, hasPattern_pat4123_iff] at h
    obtain ⟨hn₁, hn₂⟩ := h
    have hbefore (i : Fin (m + 1 + s)) (hi : i < (Fin.last m).castAdd s) :
        i = before s (i.castLT (show i.val < m from hi)) := rfl
    have hinc {a b : Fin (m + 1 + s)} (hab : a < b)
        (hb : b < (Fin.last m).castAdd s) : σ a < σ b := by
      change σ (before s (a.castLT (show a.val < m from hab.trans hb))) <
        σ (before s (b.castLT (show b.val < m from hb)))
      simp only [σ, assemble_before]
      exact prefixValue_mono t hab
    have hbound (a : Fin (m + 1 + s)) (ha : a < (Fin.last m).castAdd s) : (σ a).val ≤ m + 1 := by
      rw [hbefore a ha]
      simp only [σ, assemble_before, prefixValue]
      have := (t.succAbove (a.castLT (show a.val < m from ha))).isLt
      omega
    have hsmall {i : Fin s} (hi : (σ (after m i)).val ≤ m + 1) : (τ i).val = 0 := by
      simp only [σ, assemble_after, suffixValue] at hi
      split_ifs at hi <;> omega
    have hpair {a b c : Fin (m + 1 + s)} (ha : a ≤ (Fin.last m).castAdd s)
        (hab : a < b) (hbc : b < c) (hba : σ b < σ a) (hca : σ c < σ a)
        (hb0 : 0 < σ b) : False := by
      have hz : σ ((Fin.last m).castAdd s) = 0 := assemble_pivot t τ
      have ha' : a < (Fin.last m).castAdd s :=
        lt_of_le_of_ne ha (by rintro rfl; rw [hz] at hba; omega)
      have hb : (Fin.last m).castAdd s < b := by
        rcases lt_trichotomy b ((Fin.last m).castAdd s) with hb | rfl | hb
        · exact ((hinc hab hb).asymm hba).elim
        · rw [hz] at hb0
          exact (lt_irrefl _ hb0).elim
        · exact hb
      obtain ⟨i, rfl⟩ := suffix b hb
      obtain ⟨j, rfl⟩ := suffix c (hb.trans hbc)
      have ha'' := hbound a ha'
      have hi := hsmall (show (σ (after m i)).val ≤ m + 1 by omega)
      have hj := hsmall (show (σ (after m j)).val ≤ m + 1 by omega)
      exact ((hpos i j).mp hbc).ne (τ.injective (Fin.ext (hi.trans hj.symm)))
    change ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123
    rw [hasPattern_pat321_iff, hasPattern_pat4123_iff]
    constructor
    · rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
      by_cases ha : (Fin.last m).castAdd s < a
      · obtain ⟨i, rfl⟩ := suffix a ha
        obtain ⟨j, rfl⟩ := suffix b (ha.trans hab)
        obtain ⟨k, rfl⟩ := suffix c (ha.trans (hab.trans hbc))
        exact hn₁ ⟨i, j, k, (hpos i j).mp hab, (hpos j k).mp hbc,
          (hv k j).mp hcb, (hv j i).mp hba⟩
      · exact hpair (le_of_not_gt ha) hab hbc hba (hcb.trans hba)
          (lt_of_le_of_lt (Fin.zero_le _) hcb)
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hbc', hcd', hda⟩
      by_cases ha : (Fin.last m).castAdd s < a
      · obtain ⟨i, rfl⟩ := suffix a ha
        obtain ⟨j, rfl⟩ := suffix b (ha.trans hab)
        obtain ⟨k, rfl⟩ := suffix c (ha.trans (hab.trans hbc))
        obtain ⟨l, rfl⟩ := suffix d (ha.trans (hab.trans (hbc.trans hcd)))
        exact hn₂ ⟨i, j, k, l, (hpos i j).mp hab, (hpos j k).mp hbc, (hpos k l).mp hcd,
          (hv j k).mp hbc', (hv k l).mp hcd', (hv l i).mp hda⟩
      · exact hpair (le_of_not_gt ha) (hab.trans hbc) hcd (hcd'.trans hda) hda
          (lt_of_le_of_lt (Fin.zero_le _) hbc')

-- Among the first m + 1 positive values, exactly one is missing from the prefix.
private theorem exists_assemble {m s : ℕ} [NeZero s] {σ : Equiv.Perm (Fin (m + 1 + s))}
    (hσ : Avoids σ) (hz : σ ((Fin.last m).castAdd s) = 0) :
    ∃ (t : Fin (m + 1)) (τ : Equiv.Perm (Fin s)), assemble t τ = σ := by
  classical
  have hs := Nat.pos_of_ne_zero (NeZero.ne s)
  let B := Finset.Icc (⟨1, by omega⟩ : Fin (m + 1 + s)) ⟨m + 1, by omega⟩
  let P := Finset.univ.image (σ ∘ before (m := m) s)
  have hbefore (i : Fin m) : before s i < (Fin.last m).castAdd s := i.isLt
  have hpos {x : Fin (m + 1 + s)} (hx : x ≠ (Fin.last m).castAdd s) : 0 < (σ x).val := by
    have h := σ.injective.ne hx
    simp only [hz, ne_eq, Fin.ext_iff, Fin.val_zero] at h
    omega
  have hP : P ⊆ B := by
    rintro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨hpos (hbefore i).ne, prefix_bound hσ hz (hbefore i)⟩
  have hPc : P.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin m
    · exact σ.injective.comp (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (m + 1 + s) → ℕ) h))
  have hBc : B.card = m + 1 := by
    rw [Fin.card_Icc]
    change m + 1 + 1 - 1 = m + 1
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show (B \ P).card = 1 by
    rw [Finset.card_sdiff_of_subset hP, hBc, hPc]; omega)
  obtain ⟨huB, huP⟩ := Finset.mem_sdiff.mp (hu.symm ▸ Finset.mem_singleton_self u)
  obtain ⟨hu1, hum⟩ := Finset.mem_Icc.mp huB
  let t : Fin (m + 1) := ⟨u.val - 1, by change u.val ≤ m + 1 at hum; omega⟩
  have ht : t.val + 1 = u.val := by change 1 ≤ u.val at hu1; dsimp [t]; omega
  have hpost (i : Fin s) : (Fin.last m).castAdd s < after m i := by
    change m < m + 1 + i.val; omega
  have hlow (i : Fin s) (hi : (σ (after m i)).val ≤ m + 1) : σ (after m i) = u := by
    have hB : σ (after m i) ∈ B := Finset.mem_Icc.mpr ⟨hpos (hpost i).ne', hi⟩
    have hP' : σ (after m i) ∉ P := by
      intro h
      obtain ⟨j, -, h⟩ := Finset.mem_image.mp h
      exact ((hbefore j).trans (hpost i)).ne (σ.injective h)
    have h := Finset.mem_sdiff.mpr ⟨hB, hP'⟩
    rw [hu, Finset.mem_singleton] at h
    exact h
  let f (i : Fin s) : Fin s := ⟨(σ (after m i)).val - (m + 1), by omega⟩
  have hf (i : Fin s) : suffixValue t (f i) = σ (after m i) := by
    apply Fin.ext
    change (if (f i).val = 0 then t.val + 1 else m + 1 + (f i).val) = _
    dsimp only [f]
    split_ifs with hi
    · rw [ht, hlow i (by omega)]
    · omega
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.natAdd_injective s (m + 1)
    apply σ.injective
    rw [← hf i, ← hf j, hij]
  let τ := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨t, τ, ?_⟩
  have hshape (i : Fin m) : prefixValue s t i ∈ B ∧ prefixValue s t i ≠ u := by
    have hne := Fin.succAbove_ne t i
    simp only [ne_eq, Fin.ext_iff] at hne
    have hi := (t.succAbove i).isLt
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [prefixValue, Fin.le_def, ne_eq, Fin.ext_iff] <;> omega
  have hrange : Set.range (prefixValue s t) = Set.range (σ ∘ before (m := m) s) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      have hv : prefixValue s t i ∈ P := by
        by_contra h
        have h' := Finset.mem_sdiff.mpr ⟨(hshape i).1, h⟩
        rw [hu, Finset.mem_singleton] at h'
        exact (hshape i).2 h'
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hv
      exact ⟨j, hj⟩
    · rintro ⟨i, rfl⟩
      have hp : σ (before s i) ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      let v : Fin (m + 1) := ⟨(σ (before s i)).val - 1, by
        have := prefix_bound hσ hz (hbefore i); omega⟩
      have hv : v.val + 1 = (σ (before s i)).val := by
        have := hpos (hbefore i).ne
        dsimp [v]; omega
      have hne : v ≠ t := by
        intro he
        have h : σ (before s i) = u := Fin.ext (by rw [← hv, he, ht])
        exact huP (h ▸ hp)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, Fin.ext (by change (t.succAbove j).val + 1 = _; rw [hj, hv]; rfl)⟩
  have hmono : StrictMono (σ ∘ before (m := m) s) :=
    fun _ j h => prefix_ascending hσ hz h (hbefore j)
  have hprefix : prefixValue s t = σ ∘ before (m := m) s :=
    ((prefixValue_mono t).range_inj_of_wellFoundedLT hmono).mp hrange
  apply Equiv.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => simpa using hz.symm
    | cast i => exact (assemble_before t τ i).trans (congrFun hprefix i)
  | right i => exact (assemble_after t τ i).trans (hf i)

private theorem assemble_injective {m s : ℕ} [NeZero s] :
    Function.Injective (fun p : Fin (m + 1) × Equiv.Perm (Fin s) => assemble p.1 p.2) := by
  rintro ⟨t, τ⟩ ⟨u, υ⟩ he
  have h (i : Fin s) : suffixValue t (τ i) = suffixValue u (υ i) := by
    simpa using Equiv.congr_fun he (after m i)
  let z : Fin s := ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩
  have e := congrArg Fin.val (h (τ.symm z))
  simp only [Equiv.apply_symm_apply, suffixValue, z, ↓reduceIte] at e
  have htu : t = u := Fin.ext (by split_ifs at e <;> omega)
  subst u
  exact Prod.ext rfl (Equiv.ext fun i => (suffixValue_mono t).injective (h i))

private abbrev AtZero (m s : ℕ) :=
  {σ : Equiv.Perm (Fin (m + 1 + s)) //
    ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123 ∧ σ ((Fin.last m).castAdd s) = 0}

private noncomputable def positionEquiv (m s : ℕ) (hs : 0 < s) :
    (Fin (m + 1) × {τ : Equiv.Perm (Fin s) // Avoids τ}) ≃ AtZero m s := by
  letI : NeZero s := ⟨Nat.ne_of_gt hs⟩
  let f (p : Fin (m + 1) × {τ : Equiv.Perm (Fin s) // Avoids τ}) : AtZero m s :=
    let h := (avoids_assemble_iff p.1 p.2.val).mpr p.2.property
    ⟨assemble p.1 p.2.val, h.1, h.2, assemble_pivot p.1 p.2.val⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    have hpq := @assemble_injective m s _ (p.1, p.2.val) (q.1, q.2.val)
      (congrArg Subtype.val h)
    exact Prod.ext (congrArg (fun z : Fin (m + 1) × Equiv.Perm (Fin s) => z.1) hpq)
      (Subtype.ext (congrArg (fun z : Fin (m + 1) × Equiv.Perm (Fin s) => z.2) hpq))
  · rintro ⟨σ, h₁, h₂, hz⟩
    obtain ⟨t, τ, rfl⟩ := exists_assemble ⟨h₁, h₂⟩ hz
    exact ⟨⟨t, τ, (avoids_assemble_iff t τ).mp ⟨h₁, h₂⟩⟩, rfl⟩

/-- **Position of the smallest entry in $(321, 4123)$-avoiding permutations.** For a natural
number $m$, write $S_m(321, 4123)$ for the set of permutations of $\{0, 1, \dots, m-1\}$ that
avoid both patterns $321$ and $4123$, that is, contain neither of them. Let $n \ge 1$ and let
$j$ be a position with $j + 1 < n$. Then the number of permutations $\sigma \in S_n(321, 4123)$
with $\sigma(j) = 0$ equals $(j + 1) \cdot |S_{n-j-1}(321, 4123)|$.

In the source, positions and values start at $1$: with $k = j + 1$, the number of such
permutations with $\sigma(k) = 1$ is $k \cdot |S_{n-k}(321, 4123)|$ for $1 \le k < n$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 2. -/
public theorem card_avoid_321_4123_pos_zero (n : ℕ)
    (hn : 1 ≤ n) (j : Fin n) (hj : j.val + 1 < n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123 ∧
        σ j = ⟨0, hn⟩} =
      (j.val + 1) * Nat.card
        {σ : Equiv.Perm (Fin (n - j.val - 1)) //
          ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} := by
  obtain ⟨m, hm⟩ := j
  change m + 1 < n at hj
  generalize hsize : n - m - 1 = s
  obtain rfl : n = m + 1 + s := by omega
  have hs : 0 < s := by omega
  have h := Nat.card_congr (positionEquiv m s hs).symm
  rw [Nat.card_prod, Nat.card_fin] at h
  exact h

end MathlibExt.Combinatorics.Enumerative.Avoid3214123PositionZero
