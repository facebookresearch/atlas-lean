/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.RemainderLift.Criterion
import Mathlib.Tactic

/-!
# Translation of the occupancy cube and the obstruction to lifting
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace OnePoint
open scoped Topology OnePoint symmDiff
namespace Topology.VietorisLift

variable {D : Type*}
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

@[expose]
def flip (T : Set D) (b : B) (d : D) : Bool := by classical exact if d ∈ T then !(b d) else b d
lemma flip_twice (T : Set D) : Involutive (flip T) := by
  classical intro b; funext d; by_cases h : d ∈ T <;> simp [flip, h]
lemma flip_cont (T : Set D) : Continuous (flip T) := by
  classical
  apply continuous_pi; intro d; by_cases h : d ∈ T
  · simpa only [flip, h, ite_true, Function.comp_def] using
      (show Continuous Bool.not from continuous_of_discreteTopology).comp
        (continuous_apply (A := fun _ : D => Bool) d)
  · simpa only [flip, h, ite_false] using (continuous_apply (A := fun _ : D => Bool) d)
abbrev translation (T : Set D) : B ≃ₜ B :=
  ⟨⟨flip T, flip T, flip_twice T, flip_twice T⟩, flip_cont T, flip_cont T⟩

lemma bit_flip {T : Set D} {π : Equiv.Perm (Finset D)} {F : Finset D} {d : D} (hd : d ∈ T)
    (good : F ∉ errors (flip T) π d) : d ∈ F ∨ d ∈ π F := by
  classical by_contra ne; have pair := not_or.mp ne
  apply good; change bits (π F) d ≠ flip T (bits F) d
  have x : bits F d = false := (notMem_iff_boolIndicator ..).mp pair.1
  have y : bits (π F) d = false := (notMem_iff_boolIndicator ..).mp pair.2
  simp [flip, hd, x, y]

/-- **An infinite bit translation defeats label permutations on an uncountable base.**
If a permutation of finite labels has only finitely many errors in each coordinate against
translation by a set of bits, then either the discrete base is countable or the translated
set is finite.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem translation_obstruction (T : Set D) (π : Equiv.Perm (Finset D))
    (each : ∀ d, (errors (flip T) π d).Finite) : Countable D ∨ T.Finite := by
  classical
  by_cases cnt : Countable D
  · exact Or.inl cnt
  · right; by_contra inf
    obtain ⟨S, sub, sc, si⟩ := Set.Infinite.exists_subset_countable_infinite (s := T) inf
    have few : (⋃ d ∈ S, errors (flip T) π d).Countable := sc.biUnion fun d _ => (each d).countable
    have notall : (⋃ d ∈ S, errors (flip T) π d) ≠ univ := by
      intro eq; rw [eq] at few; have : Countable (Finset D) := countable_univ_iff.mp few
      have inj : Injective (fun d : D => ({d} : Finset D)) := Finset.singleton_injective
      exact cnt inj.countable
    obtain ⟨F, good⟩ := (ne_univ_iff_exists_notMem _).mp notall
    apply si; apply (F ∪ π F).finite_toSet.subset
    intro d hd; exact Finset.mem_union.mpr
      (bit_flip (sub hd) (fun bad => good (mem_iUnion₂.mpr ⟨d, hd, bad⟩)))

lemma finite_toggle (T : Set D) (fin : T.Finite) :
    ∃ π : Equiv.Perm (Finset D), Involutive π ∧ ∀ d, (errors (flip T) π d).Finite := by
  classical
  let G := fin.toFinset
  let f (F : Finset D) := F ∆ G
  have inv : Involutive f := fun F => by simp [f]
  refine ⟨⟨f, f, inv, inv⟩, inv, fun d => finite_empty.subset ?_⟩
  intro F bad; apply bad; change bits (F ∆ G) d = flip T (bits F) d
  by_cases t : d ∈ T <;> by_cases s : d ∈ F <;>
    simp [bits, Set.boolIndicator, flip, G, t, s, Set.mem_symmDiff]

end Topology.VietorisLift
