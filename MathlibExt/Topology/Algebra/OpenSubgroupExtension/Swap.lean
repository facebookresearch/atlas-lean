/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Overlap
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# An axis in the plane with the coordinate interchange
-/

public noncomputable section
open Set Function Topology
namespace Topology.OpenSubgroupExtension

local notation "R" => Multiplicative ℝ
local notation "P" => Fin 2 → R
local notation "S" => Equiv.Perm (Fin 2)

/-- **Coordinate permutations.** A permutation $s$ of the two coordinates acts on $\mathbb R^2$,
written multiplicatively, by permuting the coordinates. -/
@[expose]
def permute : S →* MulAut P where
  toFun s := MulEquiv.arrowCongr s (MulEquiv.refl R)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma permute_read (s : S) (x : P) (j : Fin 2) : permute s x j = x (s.symm j) := rfl

local notation "G" => P ⋊[permute] S

/-- **First axis.** The homomorphism sending $r$ to the element $((r,1),\mathrm{id})$ of the
semidirect product. -/
@[expose]
def axis : R →* G := SemidirectProduct.inl.comp
  (MonoidHom.pi fun j : Fin 2 => if j = 0 then MonoidHom.id R else 1)

lemma axis_inj : Injective axis := by
  intro x y e; have h := congrArg (fun g : G => g.left 0) e; simpa [axis] using h

/-- **Coordinate swap.** The element of the semidirect product given by the transposition of the
two coordinates. -/
@[expose]
def flip : G := SemidirectProduct.inr (Equiv.swap 0 1)

lemma swap_overlap : overlap axis flip = ⊥ := by
  apply le_antisymm _ bot_le; intro x h
  obtain ⟨y,eq⟩ := (mem_overlap axis flip x).mp h
  let f : P := ![x,1]
  have read : axis x = SemidirectProduct.inl f := by
    apply SemidirectProduct.inl_injective.eq_iff.mpr; funext j; fin_cases j <;> simp [f]
  rw [read,flip,← map_inv,← SemidirectProduct.inl_aut] at eq
  have v := congrArg (fun g : G => g.left 1) eq
  change (1 : R) = f ((Equiv.swap (0 : Fin 2) 1).symm 1) at v
  change x = 1; simpa [f] using v.symm

/-- **The coordinate swap prevents the usual topology of a real axis from extending as open.**
In the semidirect product of the additive real plane by the two coordinate permutations, the
horizontal axis with its usual real topology cannot be an open embedded subgroup for any group
topology on the ambient abstract group. Its overlap with the swapped axis is the origin, which
is not open in the prescribed real line.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
The semidirect-product obstruction is derived here. -/
theorem swap_obstruction : ¬ ∃ T, Extends axis T := by
  rintro ⟨T,e⟩
  have uniq : ∃! T, Extends axis T := ⟨T,e,fun _ k => unique_extension axis k e⟩
  have h := ((overlap_iff axis axis_inj).mp uniq flip).1
  rw [swap_overlap] at h
  exact not_isOpen_singleton (0 : ℝ) h

end Topology.OpenSubgroupExtension
