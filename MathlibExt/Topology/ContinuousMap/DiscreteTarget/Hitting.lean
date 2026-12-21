/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Count
public import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-!
# Tests by nonempty clopen sets
-/

public noncomputable section
open Set Function Topology TopologicalSpace Filter
namespace ContinuousMap.DiscreteTarget

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]

/-- **`K` meets every nonempty clopen subset of `X`.** -/
abbrev Hits (K : Set X) := ∀ U : Set X, IsClopen U → U.Nonempty → (K ∩ U).Nonempty

lemma clopen_agree [DiscreteTopology D] (f g : C(X, D)) : IsClopen {x | f x = g x} :=
  (isClopen_discrete {p : D × D | p.1 = p.2}).preimage (f.continuous.prodMk g.continuous)

lemma determines [DiscreteTopology D] {K : Set X} (h : Hits K) {f g : C(X, D)}
    (eq : EqOn f g K) : f = g := by
  ext x; by_contra ne
  obtain ⟨v,hv,hne⟩ := h _ (clopen_agree f g).compl ⟨x,ne⟩; exact hne (eq hv)

lemma change_off [Nontrivial D] (f : C(X, D)) {U : Set X} (hU : IsClopen U) {x : X} (hx : x ∈ U) :
    ∃ g : C(X, D), EqOn g f Uᶜ ∧ g x ≠ f x := by
  classical
  obtain ⟨v,hv⟩ := exists_ne (f x)
  let g : C(X, D) := ⟨U.piecewise (fun _ => v) f, Continuous.piecewise
    (fun z hz => by rw [hU.frontier_eq] at hz; exact hz.elim) continuous_const f.continuous⟩
  exact ⟨g,fun y hy => by simp [g,show y ∉ U from hy],by simpa [g,hx] using hv⟩

/-- **A clopen-hitting set determines every discrete-valued map and can be tested at one map.**
Let the discrete target have at least two points. A set meets every nonempty clopen set of the
source exactly when agreement on it with one prescribed continuous map forces equality with
that map. In particular the answer is independent of the prescribed map.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
theorem hitting_iff [DiscreteTopology D] [Nontrivial D] (f : C(X, D)) (K : Set X) :
    Hits K ↔ ∀ g : C(X, D), EqOn g f K → g = f := by
  constructor
  · exact fun h _ eq => determines h eq
  · intro unique U cl ⟨x,hx⟩; by_contra miss
    obtain ⟨g,eq,ne⟩ := change_off f cl hx
    have sub : K ⊆ Uᶜ := fun ⦃_⦄ hy hU => miss ⟨_,hy,hU⟩
    have h := unique g (fun _ hy => eq (sub hy)); exact ne (congrArg (fun q : C(X, D) => q x) h)

lemma hits_components [Finite (ConnectedComponents X)] {F : Set X} :
    Hits F ↔ Surjective (fun x : F => ConnectedComponents.mk x.val) := by
  constructor
  · intro h c; have U := (isClopen_discrete {c}).preimage ConnectedComponents.continuous_coe
    obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨v,hv,hc⟩ := h _ U ⟨x,hx⟩; exact ⟨⟨v,hv⟩,hc⟩
  · intro h U cl ⟨x,hx⟩; obtain ⟨v,hv⟩ := h (ConnectedComponents.mk x)
    exact ⟨v.val,v.property,cl.connectedComponent_subset hx (ConnectedComponents.coe_eq_coe'.mp hv)⟩

/-- **Finite clopen-hitting sets exist exactly on spaces with finitely many components.**
There exists a finite set of points meeting every nonempty clopen set if and only if the
space has finitely many connected components. No separation or local connectedness is assumed.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §25x, Problem 25.6x, printed p. 135.
-/
theorem finite_hitting (X : Type*) [TopologicalSpace X] :
    (∃ F : Set X, F.Finite ∧ Hits F) ↔ Finite (ConnectedComponents X) := by
  classical
  constructor
  · rintro ⟨F,hF,h⟩; have := hF.to_subtype
    have : Finite C(X, Fin 2) := Finite.of_injective (fun f : C(X, Fin 2) => fun x : F => f x)
      (fun _ _ e => determines h (fun x hx => congrFun e ⟨x,hx⟩))
    exact (count_maps (X := X) (D := Fin 2)).1.mp this
  · intro h; let r := surjInv (α := X) ConnectedComponents.surjective_coe
    have sec := rightInverse_surjInv (α := X) ConnectedComponents.surjective_coe
    exact ⟨range r,finite_range r,hits_components.mpr fun c => ⟨⟨r c,mem_range_self c⟩,sec c⟩⟩

end ContinuousMap.DiscreteTarget
