/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Separation.Basic

/-!
# The homotopy equivalence with the Kolmogorov quotient

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  Theorem 6.4 and its proof, pp. 10–11.
-/

public noncomputable section

open Set Function Topology ContinuousMap
open scoped unitInterval

namespace Topology.IsInducing

variable {X B Z : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Z]
  {p : C(X, B)}

/-- **Extending prescribed lifts through a surjective topology-inducing map.**
Let the topology on the total space be induced by a surjection onto a base space. A
continuous map into that base admits a continuous lift extending any assignment of lifts
on a subset of its domain. Neither openness nor closedness of the subset is required.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
proof of Theorem 6.4, pp. 10–11, for choosing representatives of indistinguishable points
in a finite space. The extension with prescribed values is derived here. -/
theorem exists_lift_extending (hp : IsInducing p) (onto : Surjective p) (k : C(Z, B))
    (A : Set Z) (u : A → X) (hu : ∀ a, p (u a) = k a) :
    ∃ l : C(Z, X), p.comp l = k ∧ ∀ a, l a.val = u a := by
  classical
  let l (z : Z) := if hz : z ∈ A then u ⟨z, hz⟩ else surjInv onto (k z)
  have eq : (p : X → B) ∘ l = k := by
    funext z; by_cases hz : z ∈ A
    · simpa only [comp_apply, l, dite_eq_left hz] using hu ⟨z, hz⟩
    · simpa only [comp_apply, l, dite_eq_right hz] using rightInverse_surjInv onto (k z)
  exact ⟨⟨l, hp.continuous_iff.mpr (eq ▸ k.continuous)⟩, ContinuousMap.ext (congrFun eq),
    fun a => dite_eq_left a.property⟩

/-- **Lifting a relative homotopy with both endpoint lifts prescribed.**
Suppose a surjection induces the topology of the total space. A specified homotopy in the
base, stationary on a marked set, lifts with both endpoint maps prescribed provided they
agree on the marks. The lift is stationary there and projects to the given homotopy at
every time and point.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
proof of Theorem 6.4, pp. 10–11, for the deformation to representatives in a finite
space. The two-endpoint lifting result for inducing surjections is derived here. -/
theorem exists_lift_homotopyRel (hp : IsInducing p) (onto : Surjective p) {f g : C(Z, X)}
    {A : Set Z} (agree : EqOn f g A) (K : (p.comp f).HomotopyRel (p.comp g) A) :
    ∃ H : f.HomotopyRel g A, ∀ t x, p (H (t, x)) = K (t, x) := by
  classical
  let D : Set (I × Z) := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ A}
  let u (a : D) := if a.val.1 = 1 then g a.val.2 else f a.val.2
  obtain ⟨l, over, fixed⟩ := hp.exists_lift_extending onto K.toHomotopy.toContinuousMap D u (by
    rintro ⟨⟨t, x⟩, ht⟩; by_cases h : t = 1
    · subst t; simp [u]
    · change p (if t = 1 then g x else f x) = K (t, x); rw [ite_eq_right h]
      rcases ht with rfl | ht | hx
      · exact (K.apply_zero x).symm
      · contradiction
      · exact (K.eq_fst t hx).symm)
  have val (t : I) (x : Z) (h : (t, x) ∈ D) : l (t, x) = if t = 1 then g x else f x :=
    fixed ⟨(t, x), h⟩
  refine ⟨⟨⟨l, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩,
    fun t x => DFunLike.congr_fun over (t, x)⟩
  · simpa using val 0 x (Or.inl rfl)
  · simpa using val 1 x (Or.inr (Or.inl rfl))
  · change l (t, x) = f x; simpa [agree hx] using val t x (Or.inr (Or.inr hx))

/-- **The exact marked obstruction to reflecting a homotopy through an inducing surjection.**
Two maps to the total space are homotopic relative to a set precisely when their projections
are relatively homotopic and the original maps themselves agree on that set. Agreement
after projection alone is not the required equality on the marks.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Theorem 6.4, pp. 10–11, for the finite Kolmogorov quotient. The marked criterion for
arbitrary inducing surjections is derived here. -/
theorem homotopicRel_iff_comp (hp : IsInducing p) (onto : Surjective p) (f g : C(Z, X))
    (A : Set Z) : f.HomotopicRel g A ↔ EqOn f g A ∧ (p.comp f).HomotopicRel (p.comp g) A := by
  refine ⟨fun H => ⟨fun _ h => H.some.fst_eq_snd h, H.comp_continuousMap p⟩, ?_⟩
  rintro ⟨eq, K⟩; obtain ⟨H, _⟩ := hp.exists_lift_homotopyRel onto eq K.some; exact ⟨H⟩

end Topology.IsInducing

namespace SeparationQuotient

variable {X : Type*} [TopologicalSpace X]

-- The bundled projection to indistinguishability classes.
abbrev projection (X : Type*) [TopologicalSpace X] : C(X, SeparationQuotient X) :=
  ⟨mk, continuous_mk⟩

private def sectionMap {s : SeparationQuotient X → X} (hs : RightInverse s mk) :
    C(SeparationQuotient X, X) :=
  ⟨s, isInducing_mk.continuous_iff.mpr (hs.comp_eq_id ▸ continuous_id)⟩

/-- **Deformation to any system of Kolmogorov representatives.**
Every choice of one representative of each indistinguishability class gives a deformation
from the identity to the representative map. It fixes the chosen representatives pointwise
and stays in the original class throughout.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
proof of Theorem 6.4, pp. 10–11, for finite spaces. No finiteness is needed here. -/
theorem deformation_to_section {s : SeparationQuotient X → X} (hs : RightInverse s mk) :
    ∃ r : C(X, X), (∀ x, r x = s (mk x)) ∧
      ∃ H : (ContinuousMap.id X).HomotopyRel r (range s), ∀ t x, mk (H (t, x)) = mk x := by
  let q := projection X
  let r := (sectionMap hs).comp q
  have hr : q.comp r = q := ContinuousMap.ext (fun x => hs (mk x))
  let k : (q.comp (ContinuousMap.id X)).HomotopyRel (q.comp r) (range s) :=
    ⟨⟨q.comp .snd, fun _ => rfl, fun x => (DFunLike.congr_fun hr x).symm⟩, fun _ _ _ => rfl⟩
  have ie : IsInducing q := isInducing_mk
  have eq : EqOn (ContinuousMap.id X) r (range s) := by
    rintro _ ⟨a, rfl⟩; exact congrArg s (hs a).symm
  obtain ⟨H, h⟩ := ie.exists_lift_homotopyRel surjective_mk eq k
  exact ⟨r, fun _ => rfl, H, h⟩

/-- **The Kolmogorov projection is a homotopy equivalence.**
The map taking a point to its indistinguishability class is a homotopy equivalence to
a $T_0$ space. Any chosen system of representatives gives the inverse map.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
Theorem 6.4 and proof, pp. 10–11, for finite spaces. The same assertion is derived here
without a finiteness assumption. -/
def equivalenceOfSection {s : SeparationQuotient X → X} (hs : RightInverse s mk) :
    X ≃ₕ SeparationQuotient X where
  toFun := projection X
  invFun := sectionMap hs
  left_inv := by
    obtain ⟨r, hr, H, _⟩ := deformation_to_section hs
    have eq : r = (sectionMap hs).comp (projection X) := ContinuousMap.ext hr
    exact eq ▸ Nonempty.intro H.symm.toHomotopy
  right_inv := by
    have eq : (projection X).comp (sectionMap hs) = .id _ := ContinuousMap.ext hs
    rw [eq]

@[simp] theorem equivalenceOfSection_apply {s : SeparationQuotient X → X} (hs : RightInverse s mk)
    (x : X) : equivalenceOfSection hs x = mk x := by rfl

@[simp] theorem equivalenceOfSection_symm_apply {s : SeparationQuotient X → X}
    (hs : RightInverse s mk) (a) : (equivalenceOfSection hs).symm a = s a := by rfl

/-- **Which prescribed points can be chosen as Kolmogorov representatives?**
There is a continuous section of the quotient whose image contains every prescribed point
if and only if the prescribed subspace is $T_0$. Equivalently, the section can return
each prescribed point from its own class.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
proof of Theorem 6.4, pp. 10–11, for an unrestricted choice of representatives in a
finite space. The criterion with prescribed points is derived here. -/
theorem exists_section_fixing_iff (A : Set X) :
    (∃ s : C(SeparationQuotient X, X), RightInverse s mk ∧ ∀ x ∈ A, s (mk x) = x) ↔ T0Space A := by
  constructor
  · rintro ⟨s, _, fix⟩; apply (t0Space_iff_inseparable A).mpr; intro a b hab
    have eq : mk a.val = mk b.val := mk_eq_mk.mpr (hab.map continuous_subtype_val)
    exact Subtype.ext ((fix _ a.property).symm.trans ((congrArg s eq).trans (fix _ b.property)))
  · intro hA
    let t : A → mk '' A := fun a => ⟨mk a.val, a.val, a.property, rfl⟩
    have bij : Bijective t := by
      constructor
      · intro a b e
        have eq : mk a.val = mk b.val := congrArg Subtype.val e
        have ind : IsInducing (Subtype.val : A → X) := IsInducing.subtypeVal
        exact (ind.inseparable_iff.mp (mk_eq_mk.mp eq)).eq
      · rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    let e := Equiv.ofBijective t bij
    have ind : IsInducing (projection X) := isInducing_mk
    obtain ⟨s, over, fix⟩ := ind.exists_lift_extending surjective_mk (ContinuousMap.id _)
      (mk '' A) (Subtype.val ∘ e.symm) (fun a => congrArg Subtype.val (e.apply_symm_apply a))
    refine ⟨s, DFunLike.congr_fun over, fun x hx => ?_⟩
    exact (fix (e ⟨x, hx⟩)).trans (congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩))

end SeparationQuotient
