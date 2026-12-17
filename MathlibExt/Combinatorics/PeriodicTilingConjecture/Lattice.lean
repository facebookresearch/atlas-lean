/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.LatticeLib.Concrete

/-!
# From `ℤ² × G₀` to `ℤ^d`

An aperiodic tile in `ℤ × ℤ × G₀`, with `G₀` a finite abelian group, yields an aperiodic tile in
`ℤ^d` for every large `d`. This is the reduction of T. Meyerovitch, S. Sanadhya and Y. Solomon,
*A note on reduction of tiling problems* (arXiv:2211.07140), Theorem 1.1 and Corollary 1.2, for
one tile: `ℤ × ℤ × G₀` is a quotient of `ℤ^d`, and a rigid "jigsaw" tile forces every tiling of
`ℤ^d` by the lifted tile to come from a tiling of the quotient. Passing from `d` to `d + 1`
keeps aperiodicity.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open Filter
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

namespace LatticeLib

/-- The group `G` admits a finite non-empty aperiodic tile. -/
def HasAperiodicTile (G : Type*) [AddCommGroup G] : Prop :=
  ∃ F : Set G, F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F

/-- Having an aperiodic tile is invariant under additive isomorphism. -/
theorem HasAperiodicTile.of_addEquiv {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (e : G ≃+ G') (h : HasAperiodicTile G) : HasAperiodicTile G' := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨e '' F, h1.image _, h2.image _, IsAperiodicTilingEquation.image_addEquiv e h3⟩

/-- An aperiodic tile in `G` gives one in `G × G'`. -/
theorem HasAperiodicTile.prod {G : Type*} (G' : Type*) [AddCommGroup G] [AddCommGroup G']
    (h : HasAperiodicTile G) : HasAperiodicTile (G × G') := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨_, h1.image _, h2.image _, IsAperiodicTilingEquation.prod_zero (G' := G') h3⟩

/-- Passing from `ℤ^d` to `ℤ^(d + m)` keeps an aperiodic tile: `F ↦ F × {0}`. -/
theorem HasAperiodicTile.fin_add {d : ℕ} (h : HasAperiodicTile (Fin d → ℤ)) (m : ℕ) :
    HasAperiodicTile (Fin (d + m) → ℤ) :=
  ((h.prod (Fin m → ℤ)).of_addEquiv
    (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin m) ℤ ℤ).symm.toAddEquiv).of_addEquiv
    (LinearEquiv.funCongrLeft ℤ ℤ finSumFinEquiv.symm).toAddEquiv

/-- An aperiodic tile in `(ℤ × ℤ) × ℤ^ι` gives one in `ℤ^d` with `d = |Fin 2 ⊕ ι|`. -/
theorem HasAperiodicTile.to_fin {ι : Type*} [Fintype ι]
    (h : HasAperiodicTile ((ℤ × ℤ) × (ι → ℤ))) :
    HasAperiodicTile (Fin (Fintype.card (Fin 2 ⊕ ι)) → ℤ) :=
  ((h.of_addEquiv (AddEquiv.prodCongr (LinearEquiv.piFinTwo ℤ fun _ => ℤ).symm.toAddEquiv
    (AddEquiv.refl _))).of_addEquiv
    (LinearEquiv.sumArrowLequivProdArrow (Fin 2) ι ℤ ℤ).symm.toAddEquiv).of_addEquiv
    (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (Fin 2 ⊕ ι)).symm).toAddEquiv

end LatticeLib

open LatticeLib

/-- An aperiodic finite non-empty tile in some `ℤ × ℤ × G₀` with `G₀` finite gives aperiodic
finite non-empty tiles in `ℤ^d` for all large `d` (Greenfeld–Tao, Corollary 1.6, via
Meyerovitch–Sanadhya–Solomon, Corollary 1.2). -/
theorem eventually_aperiodic_lattice_of_aperiodic
    (h : ∃ (G₀ : Type) (_ : AddCommGroup G₀) (_ : Finite G₀),
      ∃ F : Set (ℤ × ℤ × G₀), F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F) :
    ∀ᶠ d in atTop, ∃ F : Set (Fin d → ℤ),
      F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F := by
  obtain ⟨G₀, _, _, F, hFfin, ⟨f₀, hf₀⟩, hap⟩ := h
  classical
  let _ := Fintype.ofFinite G₀
  set e : ℤ × ℤ × G₀ ≃+ (ℤ × ℤ) × G₀ := (AddEquiv.prodAssoc : (ℤ × ℤ) × G₀ ≃+ ℤ × ℤ × G₀).symm
  set F' : Set ((ℤ × ℤ) × G₀) := e '' ((· + -f₀) '' F)
  have hap' : IsAperiodicTilingEquation F' :=
    IsAperiodicTilingEquation.image_addEquiv e (IsAperiodicTilingEquation.translate (-f₀) hap)
  have h0 : (0 : (ℤ × ℤ) × G₀) ∈ F' := ⟨f₀ + -f₀, ⟨f₀, hf₀, rfl⟩, by simp⟩
  obtain ⟨h1, h2, h3⟩ := (concreteData G₀).isAperiodicTilingEquation_lift
    ((hFfin.image _).image _) h0 hap'
  have hd : HasAperiodicTile (Fin (Fintype.card (Fin 2 ⊕ Option (Option G₀))) → ℤ) :=
    HasAperiodicTile.to_fin ⟨_, h1, h2, h3⟩
  rw [eventually_atTop]
  refine ⟨Fintype.card (Fin 2 ⊕ Option (Option G₀)), fun d hle => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact hd.fin_add m

end MathlibExt.Combinatorics.PeriodicTiling
