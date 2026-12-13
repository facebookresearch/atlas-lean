/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Characters
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# The orientation system and the complete groups in every degree
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CellularHomology.CrosscapSigns
variable {g : ℕ}
abbrev orientation (g : ℕ) : Fin g → Bool := fun _ => true

lemma difference_closed (a i : Fin g) : edge i - edge a ∈ Cycles (orientation g) := by
  rw [LinearMap.mem_ker, map_sub, lower_edge, lower_edge]; rfl

def differenceClass (a i : Fin g) := middleClass (orientation g)
  ⟨edge i - edge a, difference_closed a i⟩

lemma difference_read (a : Fin g) (i : Away a) :
    orientedMiddle (orientation g) a (fun _ => rfl) (differenceClass a i) = Pi.single i 1 := by
  unfold differenceClass; rw [oriented_read]; funext l
  change edge i.val l.val - edge a l.val = (Pi.single i 1 : Away a → ℤ) l
  by_cases h : l = i
  · subst l; simp [edge, i.property]
  · have hv : l.val ≠ i.val := fun h' => h (Subtype.ext h')
    simp [edge, h, hv, l.property]

private abbrev renumber {J T : Type} (f : J ≃ T) : (J → ℤ) ≃+ (T → ℤ) :=
  (LinearEquiv.piCongrLeft' ℤ (fun _ : J => ℤ) f).toAddEquiv

/-- **Orientation-system homology of a closed nonorientable surface.**
For a surface with $g+1$ crosscaps the integral orientation-system cellular homology is
$\mathbb Z/2$ in degree zero, $\mathbb Z^g$ in degree one, $\mathbb Z$ in degree two and
zero in higher degrees. With the marked polygon orientations, the vertex class represents
one modulo two and the top cell represents the twisted fundamental class.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336; the polygon and orientation coefficients are given in
Example 2.37, p. 141, and §3.H, pp. 329–330 and 336. The generator markings are derived here. -/
theorem orientation_groups (g : ℕ) :
    let K := complex (orientation (g + 1))
    Nonempty (K.homology 0 ≃+ ZMod 2) ∧ Nonempty (K.homology 1 ≃+ (Fin g → ℤ)) ∧
      Nonempty (K.homology 2 ≃+ ℤ) ∧ ∀ d, IsZero (K.homology (d + 3)) := by
  let e := orientation (g + 1); let a : Fin (g + 1) := 0
  exact ⟨⟨vertexParity e a rfl⟩, ⟨(orientedMiddle e a (fun _ => rfl)).trans
    (renumber (finSuccAboveEquiv a).symm)⟩, ⟨(fundamental e (fun _ => rfl)).symm⟩, higher e⟩

theorem mixed_groups (e : Fin (g + 2) → Bool) (a b : Fin (g + 2)) (ha : e a = true)
    (hb : e b = false) : Nonempty ((complex e).homology 0 ≃+ ZMod 2) ∧
    Nonempty ((complex e).homology 1 ≃+ (Fin g → ℤ) × ZMod 2) ∧ IsZero ((complex e).homology 2) ∧
    ∀ d, IsZero ((complex e).homology (d + 3)) := by
  let c := other e a b ha hb
  have hc : Fintype.card (Away c) = g := by
    change Fintype.card {i : Away a // ¬i = c} = g
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr (finSuccAboveEquiv a), Fintype.card_fin]
    simp
  exact ⟨⟨vertexParity e a ha⟩, ⟨(mixedMiddle e a b ha hb).trans
    ((renumber (Fintype.equivFinOfCardEq hc)).prodCongr (AddEquiv.refl _))⟩,
    no_top e b hb, higher e⟩

theorem trivial_groups (e : Fin (g + 1) → Bool) (h : ∀ i, e i = false) :
    Nonempty ((complex e).homology 0 ≃+ ℤ) ∧
    Nonempty ((complex e).homology 1 ≃+ (Fin g → ℤ) × ZMod 2) ∧ IsZero ((complex e).homology 2) ∧
    ∀ d, IsZero ((complex e).homology (d + 3)) := by
  let a : Fin (g + 1) := 0
  exact ⟨⟨vertexIntegral e h⟩, ⟨(trivialMiddle e a h).trans
    ((renumber (finSuccAboveEquiv a).symm).prodCongr (AddEquiv.refl _))⟩,
    no_top e a (h a), higher e⟩

end CellularHomology.CrosscapSigns
