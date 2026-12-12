/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.LatticeLib.Descend

/-!
# Tilings of `X × G₀` lift to tilings by the lifted tile

A tiling of `X × G₀` by `F` with tiling set `B` gives the tiling of `X × ℤ^ι` by the lifted tile
`F̃` with tiling set `{(x, N v) : (x, π₀ v) ∈ B}`. This is the inclusion
`N π⁻¹(Tile₀(F)) ⊆ Tile₀(F̃)` of T. Meyerovitch, S. Sanadhya and Y. Solomon, *A note on reduction
of tiling problems* (arXiv:2211.07140), Theorem 1.1. Together with `Descend` this shows that the
lifted tile of an aperiodic tile is aperiodic (their Corollary 1.2).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.LatticeLib

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture
open Jigsaw

namespace LiftData

variable {ι G₀ X : Type*} [DecidableEq ι] [AddCommGroup G₀] [AddCommGroup X]
variable {S : LiftData ι G₀} {F : Set (X × G₀)} {B : Set (X × G₀)}

variable (S B) in
/-- The lifted tiling set `{(x, N v) : (x, π₀ v) ∈ B}`. -/
def ascend : Set (X × (ι → ℤ)) := {z | ∃ v, (z.1, S.π₀ v) ∈ B ∧ z.2 = S.N • v}

/-- Every cell `(x, N q)` is the cell of some jigsaw copy of the lifted tiling. -/
theorem cell_exists (h : IsTiling F B) (x : X) (q : ι → ℤ) :
    ∃ a ∈ ascend S B, ∃ f ∈ F, a + S.cellOf f = (x, S.N • q) := by
  obtain ⟨b, hb, f, hf, he⟩ := (isTiling_iff.mp h).1 (x, S.π₀ q)
  refine ⟨(x - f.1, S.N • (q - S.σ₀ f.2)), ⟨q - S.σ₀ f.2, ?_, rfl⟩, f, hf, ?_⟩
  · have hb' : b = (x - f.1, S.π₀ q - f.2) :=
      Prod.ext (eq_sub_of_add_eq (congrArg Prod.fst he)) (eq_sub_of_add_eq (congrArg Prod.snd he))
    simpa [S.hσ, ← hb'] using hb
  · ext
    · simp [cellOf]
    · simp [cellOf, smul_sub]

/-- The jigsaw copies of the lifted tiling have distinct cells. -/
theorem cell_unique (h : IsTiling F B) {a a' : X × (ι → ℤ)} (ha : a ∈ ascend S B)
    (ha' : a' ∈ ascend S B) {f f' : X × G₀} (hf : f ∈ F) (hf' : f' ∈ F)
    (he : a + S.cellOf f = a' + S.cellOf f') : a = a' ∧ f = f' := by
  obtain ⟨v, hv, hav⟩ := ha
  obtain ⟨v', hv', hav'⟩ := ha'
  have h1 : a.1 + f.1 = a'.1 + f'.1 := by simpa [cellOf] using congrArg Prod.fst he
  have h2 : v + S.σ₀ f.2 = v' + S.σ₀ f'.2 := by
    apply S.smul_injective
    have := congrArg Prod.snd he
    simp only [Prod.snd_add, cellOf] at this
    rw [smul_add, smul_add, ← hav, ← hav', this]
  have h3 : (a.1, S.π₀ v) + f = (a'.1, S.π₀ v') + f' := by
    ext
    · exact h1
    · have := congrArg S.π₀ h2
      simpa [S.hσ] using this
  obtain ⟨e1, rfl⟩ := (isTiling_iff.mp h).2 _ hv _ hv' f hf f' hf' h3
  have hvv : v = v' := by simpa using h2
  exact ⟨Prod.ext (by simpa using congrArg Prod.fst e1) (by rw [hav, hav', hvv]), rfl⟩

/-- The cell `(x, N q)` carries the special jigsaw (`f = 0`) iff `(x, π₀ q) ∈ B`. -/
theorem cell_eq_zero_iff (h : IsTiling F B) (h0 : (0 : X × G₀) ∈ F) {a : X × (ι → ℤ)}
    (ha : a ∈ ascend S B) {f : X × G₀} (hf : f ∈ F) {x : X} {q : ι → ℤ}
    (he : a + S.cellOf f = (x, S.N • q)) : f = 0 ↔ (x, S.π₀ q) ∈ B := by
  constructor
  · rintro rfl
    obtain ⟨v, hv, hav⟩ := ha
    simp only [cellOf_zero, add_zero] at he
    subst he
    rwa [S.smul_injective hav.symm] at hv
  · intro hB
    have : ((x, S.N • q) : X × (ι → ℤ)) ∈ ascend S B := ⟨q, hB, rfl⟩
    exact ((cell_unique h ha this hf h0 (by simpa using he)).2)

/-- A box point that is not a hole of its cell and a moved domino cell of another cell
cannot coincide. -/
theorem box_ne_bump (h : IsTiling F B) (h0 : (0 : X × G₀) ∈ F) {a a' : X × (ι → ℤ)}
    (ha : a ∈ ascend S B) (ha' : a' ∈ ascend S B) {f f' : X × G₀} (hf : f ∈ F) (hf' : f' ∈ F)
    {x : X} {q q' : ι → ℤ} (hc : a + S.cellOf f = (x, S.N • q))
    (hc' : a' + S.cellOf f' = (x, S.N • q')) {k : ℕ} (hk : k < S.typ f')
    (hq : q = q' + S.w k) {r : ι → ℤ} (hr : r ∈ cell S.i₀ S.K k)
    (hd : r ∉ dents S.i₀ S.K (S.typ f)) : False := by
  by_cases hkn : k < S.n₁
  · exact hd (mem_dents_iff.mpr ⟨k, lt_of_lt_of_le hkn (n₁_le_typ f), hr⟩)
  · have hf'0 := eq_zero_of_lt_typ (not_lt.mp hkn) hk
    have hB := (cell_eq_zero_iff h h0 ha' hf' hc').mp hf'0
    have hB' : (x, S.π₀ q) ∈ B := by
      rw [hq, map_add, S.hL k (not_lt.mp hkn) (lt_of_lt_of_le hk (typ_le f')), add_zero]
      exact hB
    have hf0 := (cell_eq_zero_iff h h0 ha hf hc).mpr hB'
    subst hf0 hf'0
    exact hd (mem_dents_iff.mpr ⟨k, by simpa using hk, hr⟩)

/-- The cell of a jigsaw copy of the lifted tiling, written as `(x, N q)`. -/
theorem ascend_cell {a : X × (ι → ℤ)} (ha : a ∈ ascend S B) (f : X × G₀) :
    a + S.cellOf f = ((a + S.cellOf f).1, S.N • ((Classical.choose ha) + S.σ₀ f.2)) := by
  refine Prod.ext ?_ ?_
  · rfl
  · have e := (Classical.choose_spec ha).2
    change a.2 + S.N • S.σ₀ f.2 = S.N • (Classical.choose ha + S.σ₀ f.2)
    rw [smul_add, ← e]

/-- A tiling of `X × G₀` by `F` lifts to a tiling by the lifted tile. -/
theorem isTiling_ascend (h : IsTiling F B) (h0 : (0 : X × G₀) ∈ F) :
    IsTiling (S.lift F) (ascend S B) := by
  -- covering by jigsaw copies
  have cover : ∀ z : X × (ι → ℤ), ∃ a ∈ ascend S B, ∃ f ∈ F, ∃ τ ∈ S.T f,
      z = a + S.cellOf f + (0, τ) := by
    intro z
    obtain ⟨q, r, hr, hz⟩ := exists_smul_add S.N_pos z.2
    obtain ⟨a, ha, f, hf, hc⟩ := cell_exists h z.1 q
    by_cases hd : r ∈ dents S.i₀ S.K (S.typ f)
    · obtain ⟨k, hk, hck⟩ := mem_dents_iff.mp hd
      obtain ⟨a', ha', f', hf', hc'⟩ := cell_exists h z.1 (q - S.w k)
      have hk' : k < S.typ f' := by
        by_cases hkn : k < S.n₁
        · exact lt_of_lt_of_le hkn (n₁_le_typ f')
        · have hf0 := eq_zero_of_lt_typ (not_lt.mp hkn) hk
          have hB := (cell_eq_zero_iff h h0 ha hf hc).mp hf0
          have hB' : (z.1, S.π₀ (q - S.w k)) ∈ B := by
            rw [map_sub, S.hL k (not_lt.mp hkn) (lt_of_lt_of_le hk (typ_le f)), sub_zero]
            exact hB
          rw [(cell_eq_zero_iff h h0 ha' hf' hc').mpr hB', typ_zero]
          exact lt_of_lt_of_le hk (typ_le f)
      refine ⟨a', ha', f', hf', S.N • S.w k + r, smul_add_mem_tile hk' hck, ?_⟩
      rw [hc']; refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_add, hz]; module
    · refine ⟨a, ha, f, hf, r, mem_tile_of_mem_box hr hd, ?_⟩
      rw [hc]; refine Prod.ext ?_ ?_
      · simp
      · simp [hz]
  -- uniqueness of the jigsaw copies
  have uniq : ∀ a ∈ ascend S B, ∀ a' ∈ ascend S B, ∀ f ∈ F, ∀ f' ∈ F, ∀ τ ∈ S.T f,
      ∀ τ' ∈ S.T f', a + S.cellOf f + (0, τ) = a' + S.cellOf f' + (0, τ') →
      a = a' ∧ f = f' ∧ τ = τ' := by
    intro a ha a' ha' f hf f' hf' τ hτ τ' hτ' he
    set x := (a + S.cellOf f).1
    have hx' : (a' + S.cellOf f').1 = x := by
      have := congrArg Prod.fst he; simpa [x] using this.symm
    have hc := ascend_cell ha f
    have hc' := ascend_cell ha' f'
    rw [hx'] at hc'
    set q := Classical.choose ha + S.σ₀ f.2
    set q' := Classical.choose ha' + S.σ₀ f'.2
    obtain ⟨u, r, hr, rfl, hu⟩ := decompT hτ
    obtain ⟨u', r', hr', rfl, hu'⟩ := decompT hτ'
    have h2 : S.N • (q + u) + r = S.N • (q' + u') + r' := by
      have := congrArg Prod.snd he
      rw [hc, hc'] at this
      simp only [Prod.snd_add] at this
      rw [smul_add S.N q u, smul_add S.N q' u', add_assoc, add_assoc]; exact this
    obtain ⟨e1, rfl⟩ := eq_of_smul_add_eq hr hr' h2
    have fin : q = q' → u = u' → a = a' ∧ f = f' ∧ S.N • u + r = S.N • u' + r := by
      intro hq huu
      have hcc : a + S.cellOf f = a' + S.cellOf f' := by rw [hc, hc', hq]
      obtain ⟨r1, r2⟩ := cell_unique h ha ha' hf hf' hcc
      exact ⟨r1, r2, by rw [huu]⟩
    rcases hu with ⟨rfl, hd⟩ | ⟨k, hk, rfl, hck⟩ <;>
      rcases hu' with ⟨rfl, hd'⟩ | ⟨k', hk', rfl, hck'⟩
    · exact fin (by simpa using e1) rfl
    · exact (box_ne_bump h h0 ha ha' hf hf' hc hc' hk' (by simpa using e1) hck' hd).elim
    · exact (box_ne_bump h h0 ha' ha hf' hf hc' hc hk (by simpa using e1.symm) hck hd').elim
    · have hkk := eq_of_mem_cell (lt_of_lt_of_le hk (typ_le f))
        (lt_of_lt_of_le hk' (typ_le f')) hck hck'
      subst hkk
      exact fin (add_right_cancel e1) rfl
  rw [isTiling_iff]
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨a, ha, f, hf, τ, hτ, rfl⟩ := cover z
    exact ⟨a, ha, _, ⟨f, hf, τ, hτ, rfl⟩, by rw [add_assoc]⟩
  · rintro a ha a' ha' _ ⟨f, hf, τ, hτ, rfl⟩ _ ⟨f', hf', τ', hτ', rfl⟩ he
    obtain ⟨r1, r2, r3⟩ := uniq a ha a' ha' f hf f' hf' τ hτ τ' hτ' (by
      rw [add_assoc, add_assoc]; exact he)
    exact ⟨r1, by rw [r2, r3]⟩

/-- The lifted tile of a finite tile is finite. -/
theorem lift_finite [Finite ι] (hF : F.Finite) : (S.lift F).Finite := by
  have hbox : (box S.N : Set (ι → ℤ)).Finite := by
    have : (box S.N : Set (ι → ℤ)) = Set.pi Set.univ fun _ => Set.Ico 0 S.N := by
      ext x; simp [box, Set.mem_pi]
    rw [this]
    exact Set.Finite.pi fun _ => Set.finite_Ico _ _
  have hbump : (bumps S.i₀ S.K S.w S.K).Finite := by
    have : bumps S.i₀ S.K S.w S.K ⊆ (fun p : ℕ × Bool =>
        dent S.i₀ S.K p.1 + side S.K • S.w p.1 + if p.2 then step S.i₀ p.1 else 0) ''
        (Set.Iio S.K ×ˢ Set.univ) := by
      rintro x ⟨k, hk, rfl | rfl⟩
      · exact ⟨(k, false), ⟨hk, trivial⟩, by simp⟩
      · exact ⟨(k, true), ⟨hk, trivial⟩, by simp⟩
    exact Set.Finite.subset (Set.Finite.image _ ((Set.finite_Iio _).prod Set.finite_univ)) this
  have hT : ∀ f : X × G₀, S.T f ⊆ box S.N ∪ bumps S.i₀ S.K S.w S.K := by
    intro f τ hτ
    rcases hτ with ⟨hb, -⟩ | ⟨k, hk, he⟩
    · exact Or.inl hb
    · exact Or.inr ⟨k, lt_of_lt_of_le hk (typ_le f), he⟩
  refine Set.Finite.subset (Set.Finite.image (fun p : (X × G₀) × (ι → ℤ) =>
    S.cellOf p.1 + (0, p.2)) (hF.prod (hbox.union hbump))) ?_
  rintro _ ⟨f, hf, τ, hτ, rfl⟩
  exact ⟨(f, τ), ⟨hf, hT f hτ⟩, rfl⟩

/-- The lifted tile of a tile containing `0` is non-empty. -/
theorem lift_nonempty (h0 : (0 : X × G₀) ∈ F) : (S.lift F).Nonempty :=
  ⟨_, 0, h0, 0, zero_mem_tile _, rfl⟩

/-- **The lifted tile of an aperiodic tile is aperiodic** (Meyerovitch–Sanadhya–Solomon,
Corollary 1.2, for one tile and the quotient map `X × ℤ^ι → X × G₀`). -/
theorem isAperiodicTilingEquation_lift [Finite ι] [Finite G₀] (hF : F.Finite)
    (h0 : (0 : X × G₀) ∈ F) (hap : IsAperiodicTilingEquation F) :
    (S.lift F).Finite ∧ (S.lift F).Nonempty ∧ IsAperiodicTilingEquation (S.lift F) := by
  obtain ⟨⟨B, hB⟩, hnp⟩ := hap
  exact ⟨lift_finite hF, lift_nonempty h0, ⟨⟨_, isTiling_ascend hB h0⟩,
    fun A hA => not_isPeriodicTilingSet_of_lift h0 hnp hA⟩⟩

end LiftData

end MathlibExt.Combinatorics.PeriodicTiling.LatticeLib
