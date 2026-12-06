/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.HomogeneousSynthesis
import CSLibExt.Computability.Automata.Register.OrderedAtoms

namespace Cslib.Automata.Register.HomogeneousSynthesisTests

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Homogeneity of equality atoms and failure on a single-edge graph -/

example : Homogeneous (eqStructure ℕ) := homogeneous_eqStructure ℕ

example : Oligomorphic (eqStructure ℕ) := (homogeneous_eqStructure ℕ).oligomorphic

example : QFOrbitGuards (eqStructure ℕ) := (homogeneous_eqStructure ℕ).qfOrbitGuards

private inductive OneEdgeSig : ℕ → Type
  | edge : OneEdgeSig 2

private def oneEdge : RelStructure OneEdgeSig ℕ where
  interp | .edge, v => v 0 = 0 ∧ v 1 = 1

-- On the single-edge graph `0 → 1`, `0 ↦ 2` is a partial isomorphism on `{0}` (since neither `0`
-- nor `2` has a self-loop), yet no automorphism sends `0` to `2`. Hence `oneEdge` is not
-- homogeneous, pinpointing the hypothesis omitted when Theorem 3 fails syntactically.
example : ¬Homogeneous oneEdge := by
  intro hhom
  let S : Finset ℕ := {0}
  let f : S → ℕ := fun _ => 2
  have hf : IsPartialIso oneEdge S f := by
    refine ⟨fun a b _ => Subtype.ext (by
      have ha : a.1 = 0 := Finset.mem_singleton.mp a.2
      have hb : b.1 = 0 := Finset.mem_singleton.mp b.2
      omega), ?_⟩
    rintro _ ⟨⟩ args
    have h0 : (args 0).1 = 0 := Finset.mem_singleton.mp (args 0).2
    have h1 : (args 1).1 = 0 := Finset.mem_singleton.mp (args 1).2
    change ((args 0).1 = 0 ∧ (args 1).1 = 1) ↔ (2 = 0 ∧ 2 = 1)
    omega
  obtain ⟨π, hπ⟩ := hhom S f hf
  have h02 : π • (0 : ℕ) = 2 := hπ ⟨0, Finset.mem_singleton_self 0⟩
  have hedge : oneEdge.interp .edge ![0, 1] := ⟨rfl, rfl⟩
  have hedge' : oneEdge.interp .edge fun i => π • (![0, 1] i) :=
    (π.map_rel_iff .edge ![0, 1]).mpr hedge
  have hπ0 : π • (0 : ℕ) = 0 := hedge'.1
  omega

/-! ### Strict separation: `HasBoundedSubsupports` holds on `Perm ℕ × Perm ℕ` while
`HasSubsupports` fails -/

section GridAction

private abbrev GridGroup := Equiv.Perm ℕ × Equiv.Perm ℕ

private instance : MulAction GridGroup (ℕ × ℕ) where
  smul g p := (g.1 p.1, g.2 p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

-- On the 2D grid `ℕ × ℕ` acted on by `Perm ℕ × Perm ℕ`, `U = {(0, 0)}` (size 1) and
-- `S = {(0, 1), (1, 0)}` (size 2) both stabilize `(0, 0)`, whereas no subset `S' ⊆ S` of size at
-- most `1` stabilizes `(0, 0)`. Thus `HasSubsupports` (`B = id`) is false!
example : ¬HasSubsupports GridGroup (ℕ × ℕ) := by
  intro hsub
  obtain ⟨S', hS'sub, hS'card, hcl⟩ :=
    hsub ({(0, 0)} : Finset (ℕ × ℕ)) ({(0, 1), (1, 0)} : Finset (ℕ × ℕ))
  have hstab : ∀ g ∈ Subgroup.closure
      ({σ : GridGroup | ∀ a ∈ ({(0, 0)} : Finset (ℕ × ℕ)), σ • a = a} ∪
       {σ : GridGroup | ∀ a ∈ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)), σ • a = a}),
      g • ((0, 0) : ℕ × ℕ) = (0, 0) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem σ hσ =>
      rcases hσ with hσ | hσ
      · exact hσ (0, 0) (by simp)
      · have h1 : (σ.1 0, σ.2 1) = (0, 1) := hσ (0, 1) (by simp)
        have h2 : (σ.1 1, σ.2 0) = (1, 0) := hσ (1, 0) (by simp)
        exact Prod.ext (Prod.ext_iff.mp h1).1 (Prod.ext_iff.mp h2).2
    | one => rfl
    | mul _ _ _ _ ih₁ ih₂ => rw [mul_smul, ih₂, ih₁]
    | inv _ _ ih => rw [inv_smul_eq_iff, ih]
  have hcard1 : ({(0, 0)} : Finset (ℕ × ℕ)).card = 1 := rfl
  rw [hcard1] at hS'card
  by_cases h01 : ((0, 1) : ℕ × ℕ) ∈ S'
  · have hnot10 : ((1, 0) : ℕ × ℕ) ∉ S' := by
      intro h10
      have hle : ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)).card ≤ S'.card :=
        Finset.card_le_card fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h01
          · exact Finset.mem_singleton.mp hx' ▸ h10
      have htwo : ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)).card = 2 := by decide
      omega
    let π : GridGroup := (1, Equiv.swap 0 2)
    have hfixS' : ∀ a ∈ S', π • a = a := by
      intro a ha
      rcases Finset.mem_insert.mp (hS'sub ha) with rfl | ha'
      · change ((1 : Equiv.Perm ℕ) 0, Equiv.swap 0 2 1) = (0, 1)
        decide
      · exact absurd (Finset.mem_singleton.mp ha' ▸ ha) hnot10
    have hmove := hstab π (hcl π hfixS')
    have hne : (π • ((0, 0) : ℕ × ℕ)).2 = 2 := by
      change Equiv.swap 0 2 0 = 2
      decide
    rw [hmove] at hne
    omega
  · let π : GridGroup := (Equiv.swap 0 2, 1)
    have hfixS' : ∀ a ∈ S', π • a = a := by
      intro a ha
      rcases Finset.mem_insert.mp (hS'sub ha) with rfl | ha'
      · exact absurd ha h01
      · rw [Finset.mem_singleton.mp ha']
        change (Equiv.swap 0 2 1, (1 : Equiv.Perm ℕ) 0) = (1, 0)
        decide
    have hmove := hstab π (hcl π hfixS')
    have hne : (π • ((0, 0) : ℕ × ℕ)).1 = 2 := by
      change Equiv.swap 0 2 0 = 2
      decide
    rw [hmove] at hne
    omega

end GridAction

/-! ### Theorem 3 and Theorem 2 over `(ℚ, ≤)` via bounded subsupports -/

example {S : Type*} [Finite S] {L : Language (S × ℚ)}
    (hL : IsEquivariantLang (RelAut (orderStructure ℚ)) L) :
    IsDRARecognizable (orderStructure ℚ) L ↔
      OrbitFinite (RelAut (orderStructure ℚ)) ℚ (Set.univ : Set (DataNerodeClass L hL)) :=
  draRecognizable_iff_orbitFinite_nerodeClass_of_boundedSubsupports
    oligomorphic_orderStructure qfOrbitGuards_orderStructure
    supportIntersection_orderStructure.hasBoundedSubsupports hL

example {S : Type*} [Finite S] {L : Language (S × ℚ)}
    (hL : IsOneNRARecognizable (orderStructure ℚ) L)
    (hLc : IsOneNRARecognizable (orderStructure ℚ) Lᶜ) :
    IsDRARecognizable (orderStructure ℚ) L ∧ IsDRARecognizable (orderStructure ℚ) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_boundedSubsupports
    admitsWQO_orderStructure oligomorphic_orderStructure qfOrbitGuards_orderStructure
    supportIntersection_orderStructure.hasBoundedSubsupports hL hLc

end Cslib.Automata.Register.HomogeneousSynthesisTests
