/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.List.Lex
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Maximizing the ordered Walsh spectrum selects a unique table in each symmetry class.**
Fix a list containing all cube frequencies, for instance ordered by degree and then
lexicographically. Fix a group of allowed input bijections, such as signed coordinate
permutations. Among the relabelings of each real-valued table on the cube, exactly one *table*
maximizes the full coefficient list lexicographically. Uniqueness is asserted for the table, not
for the relabeling that attains it. Two tables have the same selected table if and only if one
is an allowed relabeling of the other.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.30(b–c,e), p. 39, which asks for well-defined Fourier
canonical forms for coordinate permutations and their signed extensions. The finite-orbit
lexicographic construction is proved here for an arbitrary subgroup of input bijections and any
exhaustive frequency order; no efficient runtime is claimed. -/
theorem canonical_walsh_orbit {n : ℕ} (G : Subgroup (Equiv.Perm (BoolCube n)))
    (order : List (Finset (Fin n))) (all : ∀ S, S ∈ order) :
    let key := fun f => order.map (boolFourierCoeff n f)
    let same := fun (f g : BoolCube n → ℝ) => ∃ p : G, g = f ∘ (p : Equiv.Perm _)
    ∃ can : (BoolCube n → ℝ) → BoolCube n → ℝ,
      (∀ f, same f (can f) ∧ ∀ g, same f g → key g ≤ key (can f)) ∧
      (∀ f g, same f g → (key (can f) ≤ key g ↔ g=can f)) ∧
        ∀ f g, can f = can g ↔ same f g := by
  classical
  intro key same
  have inj : Function.Injective key := by
    intro f g eq; apply boolFourierCoeff_injective; funext S
    exact (List.map_inj_left.mp eq) S (all S)
  have refl f : same f f := ⟨1,rfl⟩
  have trans {f g h} (hg : same f g) (hh : same g h) : same f h := by
    obtain ⟨p,rfl⟩ := hg; obtain ⟨q,rfl⟩ := hh; exact ⟨p*q,rfl⟩
  have sym {f g} (h : same f g) : same g f := by
    obtain ⟨p,rfl⟩ := h; refine ⟨p⁻¹,?_⟩; funext x; simp [Function.comp_def]
  have best (f : BoolCube n → ℝ) : ∃ g,same f g ∧ ∀ t,same f t → key t≤key g := by
    obtain ⟨p,_,h⟩ := (univ : Finset G).exists_max_image
      (fun p : G => key (f ∘ (p : Equiv.Perm _))) univ_nonempty
    refine ⟨_,⟨p,rfl⟩,?_⟩; rintro _ ⟨q,rfl⟩; exact h q (mem_univ _)
  choose can orbit maximal using best
  refine ⟨can,fun f => ⟨orbit f,maximal f⟩,?_,?_⟩
  · intro f g hg; exact ⟨fun e => inj (le_antisymm (maximal f g hg) e),fun e => e ▸ le_rfl⟩
  · intro f g; constructor
    · intro h; exact trans (orbit f) (h ▸ sym (orbit g))
    · intro h; apply inj; exact le_antisymm (maximal g _ (trans (sym h) (orbit f)))
        (maximal f _ (trans h (orbit g)))

end BooleanCube
