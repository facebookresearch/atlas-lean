/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.BoxSurfaceVolume
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.Clusters
public import MathlibExt.Probability.Percolation.InfiniteClusterCount
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneUniqueness
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.TrifurcationCount
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ForestPeel
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.DivergentArmOrder
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ClawDivergentArmOrder
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedSpanningForest
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedTreeArmSelection
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CoverArmDivergence
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.ArmDivergenceRank
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.RootedArmDivergence

/-!
# Global-cut down-arm data

Global-cut down-arm data are the rooted down-arm forest; with an injective rank they give the
bundled forest, rooted arm divergence and the count, and up-arm funnelling gives them.

## i. Overview

`bc30_GlobalCutDownArmData ω n rank` is defined as `bc29_RootedDownArmForest ω n rank`. With a rank
injective on trifurcations it gives the bundled rooted down-arm forest, rooted arm divergence and
the count bound. It holds with no trifurcation, one trifurcation, a chain of three or a claw. Up-arm
funnelling `bc30_UpArmFunneling` gives it, and its clauses are consistent on `ℤ¹`.

**Fidelity.** The results here are proved as stated. The Burton–Keane route that assumed the bundled
down-arm forest for every configuration and box was deleted in the central cleanup: its hypothesis
implies the configuration-wide trifurcation bound refuted by `tfc_not_forall_Tcount_le_boundary`, so
it was vacuous.

## ii. Key results

- `bc30_bundledRootedDownArmForest_of_data` : the bundled forest from the data.
- `bc30_Tcount_le_boundary_of_data` : the count bound.

## iii. Table of contents

- A. Down-arm data
- B. Examples
- C. Up-arm funnelling

## iv. References

- R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501–505.
-/

@[expose] public section

open Set SimpleGraph Finset MeasureTheory
open scoped BigOperators ENNReal NNReal

open StatMech.Lattice StatMech.ConfigSpace

namespace StatMech.Walls

open StatMech.Percolation

variable {d : ℕ}

/-! ## A. Down-arm data -/

/-- Global-cut down-arm data along `rank`, defined as `bc29_RootedDownArmForest ω n rank`. -/
def bc30_GlobalCutDownArmData (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (rank : Site d → ℕ ×ₗ ℕ) : Prop :=
  bc29_RootedDownArmForest ω n rank

lemma bc30_globalCutDownArmData_iff_rootedDownArmForest (ω : ConfigSpace (Sym2 (Site d)))
    (n : ℕ) (rank : Site d → ℕ ×ₗ ℕ) :
    bc30_GlobalCutDownArmData ω n rank ↔ bc29_RootedDownArmForest ω n rank :=
  Iff.rfl

lemma bc30_bundledRootedDownArmForest_of_data (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (rank : Site d → ℕ ×ₗ ℕ)
    (hinj : ∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x ≠ rank y)
    (hdata : bc30_GlobalCutDownArmData ω n rank) :
    bc29_BundledRootedDownArmForest ω n :=
  ⟨rank, hinj, hdata⟩

lemma bc30_bundled_iff_existsRankData (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) :
    bc29_BundledRootedDownArmForest ω n ↔
      ∃ rank : Site d → ℕ ×ₗ ℕ,
        (∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
          x ≠ y → Connected d ω x y → rank x ≠ rank y) ∧
        bc30_GlobalCutDownArmData ω n rank :=
  Iff.rfl

lemma bc30_bundledRootedDownArmForest_of_dataForDepthRank (ω : ConfigSpace (Sym2 (Site d)))
    (n : ℕ)
    (h : ∃ rank : Site d → ℕ ×ₗ ℕ,
      (∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
        x ≠ y → Connected d ω x y → rank x ≠ rank y) ∧
      bc30_GlobalCutDownArmData ω n rank) :
    bc29_BundledRootedDownArmForest ω n :=
  h

lemma bc30_rootedArmDivergence_of_data (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (rank : Site d → ℕ ×ₗ ℕ)
    (hinj : ∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x ≠ rank y)
    (hdata : bc30_GlobalCutDownArmData ω n rank) :
    rfp_RootedArmDivergence ω n :=
  bc29_rootedArmDivergence_of_bundled ω n
    (bc30_bundledRootedDownArmForest_of_data ω n rank hinj hdata)

lemma bc30_Tcount_le_boundary_of_data (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hn : 1 ≤ n) (rank : Site d → ℕ ×ₗ ℕ)
    (hinj : ∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x ≠ rank y)
    (hdata : bc30_GlobalCutDownArmData ω n rank) :
    Tcount d ω n ≤ boxSV_boundaryCard d n :=
  bc29_Tcount_le_boundary_of_rootedDownArmForest ω n hn
    (bc30_bundledRootedDownArmForest_of_data ω n rank hinj hdata)

/-! ## B. Examples -/

lemma bc30_globalCutDownArmData_of_noTrif (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (rank : Site d → ℕ ×ₗ ℕ)
    (hno : ∀ x, x ∈ box d n → ¬ IsTrifurcation d ω x) :
    bc30_GlobalCutDownArmData ω n rank := by
  refine ⟨id, ?_, ?_⟩
  · intro x hxbox htri; exact absurd htri (hno x hxbox)
  · intro x hxbox htri; exact absurd htri (hno x hxbox)

lemma bc30_globalCutDownArmData_of_uniqueTrif (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (rank : Site d → ℕ ×ₗ ℕ)
    {x₀ a : Site d} (hx0box : x₀ ∈ box d n) (htri0 : IsTrifurcation d ω x₀)
    (habox : a ∈ box d n) (haconn : Connected d ω x₀ a)
    (hainf : (cluster d (removeSites (tfc_trifFinset ω n) ω) a).Infinite)
    (huniq : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀) :
    bc30_GlobalCutDownArmData ω n rank := by
  refine ⟨fun _ => a, ?_, ?_⟩
  · intro x hxbox htri
    have hx0 : x = x₀ := huniq x hxbox htri
    subst hx0
    exact ⟨habox, haconn, hainf⟩
  · intro x hxbox htri y hybox htriy hxy _ _
    exact absurd ((huniq x hxbox htri).trans (huniq y hybox htriy).symm) hxy

/-- For pairwise distinct sites `x₀`, `m`, `g`, the chain rank sending `x₀ ↦ (0, 0)`, `m ↦ (1, 0)`
and every other site to `(2, 0)` never puts `m` below `x₀`, `g` below `x₀`, or `g` below `m`. -/
private lemma bc30_threeChainRank_not_lt {x₀ m g : Site d}
    (hx0m : x₀ ≠ m) (hx0g : x₀ ≠ g) (hmg : m ≠ g) :
    let rank : Site d → ℕ ×ₗ ℕ := fun z => if z = x₀ then toLex (0, 0)
      else if z = m then toLex (1, 0) else toLex (2, 0)
    ¬ rank m < rank x₀ ∧ ¬ rank g < rank x₀ ∧ ¬ rank g < rank m := by
  intro rank
  simp [rank, hx0m.symm, hx0g.symm, hmg.symm, Prod.Lex.toLex_lt_toLex]

lemma bc30_globalCutDownArmData_of_threeChain (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    {x₀ m g : Site d} (b : Site d → Site d)
    (hx0box : x₀ ∈ box d n) (hmbox : m ∈ box d n) (hgbox : g ∈ box d n)
    (hx0m : x₀ ≠ m) (hx0g : x₀ ≠ g) (hmg : m ≠ g)
    (hthree : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀ ∨ x = m ∨ x = g)
    (hbx0 : b x₀ ∈ box d n ∧ Connected d ω x₀ (b x₀) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x₀)).Infinite)
    (hbm : b m ∈ box d n ∧ Connected d ω m (b m) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b m)).Infinite)
    (hbg : b g ∈ box d n ∧ Connected d ω g (b g) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b g)).Infinite)
    (hsxm : ¬ Connected d (removeSite m ω) (b m) (b x₀))
    (hsxg : ¬ Connected d (removeSite g ω) (b g) (b x₀))
    (hsmg : ¬ Connected d (removeSite g ω) (b g) (b m)) :
    bc30_GlobalCutDownArmData ω n
      (fun z => if z = x₀ then toLex (0, 0)
                else if z = m then toLex (1, 0) else toLex (2, 0)) := by
  obtain ⟨hmx0, hgx0, hgm⟩ := bc30_threeChainRank_not_lt hx0m hx0g hmg
  rw [bc30_globalCutDownArmData_iff_rootedDownArmForest]
  refine ⟨b, ?_, ?_⟩
  · intro x hxbox htri
    rcases hthree x hxbox htri with rfl | rfl | rfl
    · exact hbx0
    · exact hbm
    · exact hbg
  · intro x hxbox htri y hybox htriy hxy _ hlt
    rcases hthree x hxbox htri with rfl | rfl | rfl <;>
      rcases hthree y hybox htriy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hsxm
    · exact hsxg
    · exact absurd hlt hmx0
    · exact absurd rfl hxy
    · exact hsmg
    · exact absurd hlt hgx0
    · exact absurd hlt hgm
    · exact absurd rfl hxy

/-- For an injective `y : Fin 3 → Site d` with every `y i ≠ x₀`, the claw rank sending
`x₀ ↦ (0, 0)`, `y i ↦ (1, i)` and every other site to `(2, 0)` never puts a `y j` below `x₀`, and
puts `y j` below `y i` only when `j < i`. -/
private lemma bc30_clawRank_lt (x₀ : Site d) (y : Fin 3 → Site d)
    (hyinj : Function.Injective y) (hne : ∀ i, x₀ ≠ y i) :
    let rank : Site d → ℕ ×ₗ ℕ := fun z => if z = x₀ then toLex (0, 0)
      else if h : ∃ i, z = y i then toLex (1, (h.choose : ℕ)) else toLex (2, 0)
    (∀ j, ¬ rank (y j) < rank x₀) ∧ ∀ i j, rank (y j) < rank (y i) → (j : ℕ) < i := by
  intro rank
  have hry : ∀ i, rank (y i) = toLex (1, (i : ℕ)) := by
    intro i
    have hex : ∃ k, y i = y k := ⟨i, rfl⟩
    simp [rank, (hne i).symm, hex, hyinj hex.choose_spec.symm]
  refine ⟨fun j => ?_, fun i j => ?_⟩
  · simp [hry, rank, Prod.Lex.toLex_lt_toLex]
  · simp [hry, Prod.Lex.toLex_lt_toLex]

lemma bc30_globalCutDownArmData_of_claw (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (x₀ : Site d) (y : Fin 3 → Site d) (b : Site d → Site d)
    (hx0box : x₀ ∈ box d n)
    (hydata : ∀ i, y i ∈ box d n ∧ x₀ ≠ y i ∧ Connected d ω x₀ (y i))
    (hyinj : Function.Injective y)
    (hsingle : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀ ∨ ∃ i, x = y i)
    (hbx0 : b x₀ ∈ box d n ∧ Connected d ω x₀ (b x₀) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x₀)).Infinite)
    (hby : ∀ i, b (y i) ∈ box d n ∧ Connected d ω (y i) (b (y i)) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b (y i))).Infinite)
    (hsx0 : ∀ i, ¬ Connected d (removeSite (y i) ω) (b (y i)) (b x₀))
    (hssib : ∀ i j : Fin 3, (j : ℕ) < i →
      ¬ Connected d (removeSite (y i) ω) (b (y i)) (b (y j))) :
    bc30_GlobalCutDownArmData ω n
      (fun z => if z = x₀ then toLex (0, 0)
                else if h : ∃ i, z = y i then toLex (1, (h.choose : ℕ)) else toLex (2, 0)) := by
  obtain ⟨hyx0, hyy⟩ := bc30_clawRank_lt x₀ y hyinj (fun i => (hydata i).2.1)
  rw [bc30_globalCutDownArmData_iff_rootedDownArmForest]
  refine ⟨b, ?_, ?_⟩
  · intro x hxbox htri
    rcases hsingle x hxbox htri with rfl | ⟨i, rfl⟩
    · exact hbx0
    · exact hby i
  · intro x hxbox htri yv hyvbox htriv hxy hconn hlt
    rcases hsingle yv hyvbox htriv with rfl | ⟨i, rfl⟩
    · rcases hsingle x hxbox htri with rfl | ⟨j, rfl⟩
      · exact absurd rfl hxy
      · exact absurd hlt (hyx0 j)
    · rcases hsingle x hxbox htri with rfl | ⟨j, rfl⟩
      · exact hsx0 i
      · exact hssib i j (hyy i j hlt)

/-! ## C. Up-arm funnelling -/

/-- Up-arm funnelling along `rank`: arm ends `b x ∈ B_n` connected to each trifurcation `x` of
`B_n`, with clusters infinite after all trifurcations of `B_n` are removed, and up-arm sites `u y`
such that, after removing `y`, `b y` is cut from `u y` while the ends of lower connected
trifurcations reach `u y`. -/
def bc30_UpArmFunneling (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (rank : Site d → ℕ ×ₗ ℕ) : Prop :=
  ∃ (b : Site d → Site d) (u : Site d → Site d),
    (∀ x, x ∈ box d n → IsTrifurcation d ω x →
      b x ∈ box d n ∧ Connected d ω x (b x) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x)).Infinite) ∧
    (∀ y, y ∈ box d n → IsTrifurcation d ω y →
      ¬ Connected d (removeSite y ω) (b y) (u y)) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x < rank y →
      Connected d (removeSite y ω) (b x) (u y))

lemma bc30_globalCutDownArmData_of_upArmFunneling (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (rank : Site d → ℕ ×ₗ ℕ) (h : bc30_UpArmFunneling ω n rank) :
    bc30_GlobalCutDownArmData ω n rank := by
  obtain ⟨b, u, hbdata, hdown, hfun⟩ := h
  refine ⟨b, hbdata, ?_⟩
  intro x hxbox htri y hybox htriy hxy hconn hlt
  have hfunxy : Connected d (removeSite y ω) (b x) (u y) :=
    hfun x hxbox htri y hybox htriy hxy hconn hlt
  have hdowny : ¬ Connected d (removeSite y ω) (b y) (u y) := hdown y hybox htriy
  intro hbybx
  exact hdowny (hbybx.trans hfunxy)

lemma bc30_bundledRootedDownArmForest_of_upArmFunneling (ω : ConfigSpace (Sym2 (Site d)))
    (n : ℕ) (rank : Site d → ℕ ×ₗ ℕ)
    (hinj : ∀ x, x ∈ box d n → IsTrifurcation d ω x → ∀ y, y ∈ box d n → IsTrifurcation d ω y →
      x ≠ y → Connected d ω x y → rank x ≠ rank y)
    (h : bc30_UpArmFunneling ω n rank) :
    bc29_BundledRootedDownArmForest ω n :=
  bc30_bundledRootedDownArmForest_of_data ω n rank hinj
    (bc30_globalCutDownArmData_of_upArmFunneling ω n rank h)

lemma bc30_upArmFunneling_of_claw (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (x₀ : Site d) (y : Fin 3 → Site d) (b : Site d → Site d)
    (hx0box : x₀ ∈ box d n)
    (hydata : ∀ i, y i ∈ box d n ∧ x₀ ≠ y i ∧ Connected d ω x₀ (y i))
    (hyinj : Function.Injective y)
    (hsingle : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀ ∨ ∃ i, x = y i)
    (hbx0 : b x₀ ∈ box d n ∧ Connected d ω x₀ (b x₀) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x₀)).Infinite)
    (hby : ∀ i, b (y i) ∈ box d n ∧ Connected d ω (y i) (b (y i)) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b (y i))).Infinite)
    (hx0down : ¬ Connected d (removeSite x₀ ω) (b x₀) x₀)
    (hsx0 : ∀ i, ¬ Connected d (removeSite (y i) ω) (b (y i)) (b x₀))
    (hsibfun : ∀ i j : Fin 3, (j : ℕ) < i →
      Connected d (removeSite (y i) ω) (b (y j)) (b x₀)) :
    bc30_UpArmFunneling ω n
      (fun z => if z = x₀ then toLex (0, 0)
                else if h : ∃ i, z = y i then toLex (1, (h.choose : ℕ)) else toLex (2, 0)) := by
  obtain ⟨hyx0, hyy⟩ := bc30_clawRank_lt x₀ y hyinj (fun i => (hydata i).2.1)
  refine ⟨b, (fun z => if z = x₀ then x₀ else b x₀), ?_, ?_, ?_⟩
  · intro x hxbox htri
    rcases hsingle x hxbox htri with rfl | ⟨i, rfl⟩
    · exact hbx0
    · exact hby i
  · intro yv hyvbox htriv
    rcases hsingle yv hyvbox htriv with rfl | ⟨i, rfl⟩
    · simpa using hx0down
    · have hne : y i ≠ x₀ := (hydata i).2.1.symm
      simp only [ite_eq_right hne]; exact hsx0 i
  · intro x hxbox htri yv hyvbox htriv hxy hconn hlt
    rcases hsingle yv hyvbox htriv with rfl | ⟨i, rfl⟩
    · rcases hsingle x hxbox htri with rfl | ⟨j, rfl⟩
      · exact absurd rfl hxy
      · exact absurd hlt (hyx0 j)
    · have hne : y i ≠ x₀ := (hydata i).2.1.symm
      simp only [ite_eq_right hne]
      rcases hsingle x hxbox htri with rfl | ⟨j, rfl⟩
      · exact connected_rfl
      · exact hsibfun i j (hyy i j hlt)

lemma bc30_upArmFunneling_clauses_consistent :
    ∃ (ω : ConfigSpace (Sym2 (Site 1))) (y by' uy bx₁ bx₂ : Site 1),
      ¬ Connected 1 (removeSite y ω) by' uy ∧
      Connected 1 (removeSite y ω) bx₁ uy ∧
      ¬ Connected 1 (removeSite y ω) by' bx₂ ∧
      Connected 1 (removeSite y ω) bx₂ uy := by
  refine ⟨rfp_ωpath, rfp_p1, rfp_p2, rfp_p0, rfp_p0, rfp_p0, ?_, ?_, ?_, ?_⟩
  · exact fun h => rfp_consistency_crossed h
  · exact connected_rfl
  · exact fun h => rfp_consistency_crossed h
  · exact connected_rfl

lemma bc30_upArmFunneling_of_threeChain (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    {x₀ m g : Site d} (b : Site d → Site d)
    (hx0box : x₀ ∈ box d n) (hmbox : m ∈ box d n) (hgbox : g ∈ box d n)
    (hx0m : x₀ ≠ m) (hx0g : x₀ ≠ g) (hmg : m ≠ g)
    (hthree : ∀ x, x ∈ box d n → IsTrifurcation d ω x → x = x₀ ∨ x = m ∨ x = g)
    (hbx0 : b x₀ ∈ box d n ∧ Connected d ω x₀ (b x₀) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b x₀)).Infinite)
    (hbm : b m ∈ box d n ∧ Connected d ω m (b m) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b m)).Infinite)
    (hbg : b g ∈ box d n ∧ Connected d ω g (b g) ∧
      (cluster d (removeSites (tfc_trifFinset ω n) ω) (b g)).Infinite)
    (hx0down : ¬ Connected d (removeSite x₀ ω) (b x₀) x₀)
    (hmdown : ¬ Connected d (removeSite m ω) (b m) (b x₀))
    (hgdown : ¬ Connected d (removeSite g ω) (b g) (b m))
    (hfunx0g : Connected d (removeSite g ω) (b x₀) (b m)) :
    bc30_UpArmFunneling ω n
      (fun z => if z = x₀ then toLex (0, 0)
                else if z = m then toLex (1, 0) else toLex (2, 0)) := by
  obtain ⟨hmx0, hgx0, hgm⟩ := bc30_threeChainRank_not_lt hx0m hx0g hmg
  refine ⟨b, (fun z => if z = x₀ then x₀ else if z = m then b x₀ else b m), ?_, ?_, ?_⟩
  · intro x hxbox htri
    rcases hthree x hxbox htri with rfl | rfl | rfl
    · exact hbx0
    · exact hbm
    · exact hbg
  · intro yv hyvbox htriv
    rcases hthree yv hyvbox htriv with rfl | rfl | rfl
    · simpa using hx0down
    · simp only [ite_eq_right hx0m.symm]; exact hmdown
    · simp only [ite_eq_right hx0g.symm, ite_eq_right hmg.symm]; exact hgdown
  · intro x hxbox htri yv hyvbox htriv hxy hconn hlt
    rcases hthree yv hyvbox htriv with rfl | rfl | rfl
    · rcases hthree x hxbox htri with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact absurd hlt hmx0
      · exact absurd hlt hgx0
    · simp only [ite_eq_right hx0m.symm]
      rcases hthree x hxbox htri with rfl | rfl | rfl
      · exact connected_rfl
      · exact absurd rfl hxy
      · exact absurd hlt hgm
    · simp only [ite_eq_right hx0g.symm, ite_eq_right hmg.symm]
      rcases hthree x hxbox htri with rfl | rfl | rfl
      · exact hfunx0g
      · exact connected_rfl
      · exact absurd rfl hxy

end StatMech.Walls
