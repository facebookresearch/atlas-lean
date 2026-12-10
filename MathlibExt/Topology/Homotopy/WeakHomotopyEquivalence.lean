/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy

/-!
# Weak homotopy equivalences of spaces

Use the map of path-component sets in degree zero and the induced homomorphisms of cubical
homotopy groups based at each point in positive degree. Keeping the component condition separate
also tests maps out of the empty space, where there is no basepoint.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, p. 340
  (the degree-zero cube), p. 342 (induced maps), and “CW Approximation”, p. 352 (weak homotopy
  equivalences). Page numbers here are those of that edition.
-/

@[expose] public section

open Topology HomotopyGroup

namespace ContinuousMap

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Weak homotopy equivalence.** A continuous map $f:X\to Y$ is a weak homotopy equivalence
if it induces a bijection of the sets of path components and, for every $x\in X$ and every
$n\ge1$, the homomorphism $f_*:\pi_n(X,x)\to\pi_n(Y,f(x))$ is an isomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 340 (degree zero) and “CW Approximation”, p. 352. -/
def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) ∧
    ∀ (x : X) (n : ℕ), Function.Bijective (mapOfEqMonoidHom (N := Fin (n + 1)) f (x := x) rfl)

/-- **Naturality in degree zero.** Via the identification of zero-dimensional cubical classes
with path components, postcomposition by $f:X\to Y$ agrees with the function taking the
component of $x$ to the component of $f(x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 340 (degree zero) and p. 342 (postcomposition). -/
theorem pi0EquivZerothHomotopy_mapOfEq (f : C(X, Y)) (x : X) (a : π_ 0 X x) :
    pi0EquivZerothHomotopy (mapOfEq f rfl a) =
      TopCat.zerothHomotopyMap (TopCat.ofHom f) (pi0EquivZerothHomotopy a) := by
  induction a using Quotient.inductionOn with | h p => rfl

private theorem pi0_bijective_iff (f : C(X, Y)) (x : X) :
    Function.Bijective (mapOfEq (N := Fin 0) f (x := x) rfl) ↔
      Function.Bijective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) := by
  let e : π_ 0 X x ≃ ZerothHomotopy X := pi0EquivZerothHomotopy
  let d : π_ 0 Y (f x) ≃ ZerothHomotopy Y := pi0EquivZerothHomotopy
  have h : d ∘ mapOfEq f rfl = TopCat.zerothHomotopyMap (TopCat.ofHom f) ∘ e :=
    funext (pi0EquivZerothHomotopy_mapOfEq f x)
  rw [← Function.Bijective.of_comp_iff' d.bijective, h,
    Function.Bijective.of_comp_iff _ e.bijective]

/-- **Testing in all cubical degrees.** For a nonempty source, $f:X\to Y$ is a weak homotopy
equivalence if and only if for every basepoint $x\in X$ the induced map on based cubical
homotopy classes is bijective in every degree $n\ge0$, including degree zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340 and 352. -/
theorem isWeakHomotopyEquivalence_iff_forall_pi [Nonempty X] (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence ↔ ∀ (x : X) (n : ℕ),
      Function.Bijective (mapOfEq (N := Fin n) f (x := x) rfl) := by
  constructor
  · rintro ⟨h₀, h⟩ x (_ | n)
    · exact (pi0_bijective_iff f x).mpr h₀
    · exact h x n
  · intro h
    exact ⟨(pi0_bijective_iff f (Classical.arbitrary X)).mp (h _ 0), fun x n ↦ h x (n + 1)⟩

namespace IsWeakHomotopyEquivalence

private theorem comp_pi (g : C(Y, Z)) (f : C(X, Y)) (x : X) (n : ℕ) :
    mapOfEq (N := Fin n) (g.comp f) (x := x) rfl =
      mapOfEq g (x := f x) rfl ∘ mapOfEq f rfl := mapOfEq_comp g f rfl rfl

private theorem comp_zero (g : C(Y, Z)) (f : C(X, Y)) :
    TopCat.zerothHomotopyMap (TopCat.ofHom (g.comp f)) =
      TopCat.zerothHomotopyMap (TopCat.ofHom g) ∘ TopCat.zerothHomotopyMap (TopCat.ofHom f) :=
  funext (TopCat.zerothHomotopyMap_comp_apply _ _)

theorem comp {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsWeakHomotopyEquivalence)
    (hf : f.IsWeakHomotopyEquivalence) : (g.comp f).IsWeakHomotopyEquivalence := by
  refine ⟨comp_zero g f ▸ hg.1.comp hf.1, fun x n ↦ ?_⟩
  rw [coe_mapOfEqMonoidHom, comp_pi]
  exact (hg.2 (f x) n).comp (hf.2 x n)

theorem of_postcomp {g : C(Y, Z)} {f : C(X, Y)} (h : (g.comp f).IsWeakHomotopyEquivalence)
    (hg : g.IsWeakHomotopyEquivalence) : f.IsWeakHomotopyEquivalence := by
  refine ⟨(Function.Bijective.of_comp_iff' hg.1 _).mp (comp_zero g f ▸ h.1), fun x n ↦ ?_⟩
  apply (Function.Bijective.of_comp_iff' (hg.2 (f x) n) _).mp
  simpa only [coe_mapOfEqMonoidHom, ← comp_pi] using h.2 x n

end IsWeakHomotopyEquivalence

/-- **Homeomorphisms are weak homotopy equivalences.** A homeomorphism $X\to Y$ induces a
bijection on path components and isomorphisms on positive-degree homotopy groups at every
basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 342 (homotopy invariance) and p. 352 (weak homotopy equivalences). -/
theorem _root_.Homeomorph.isWeakHomotopyEquivalence (e : X ≃ₜ Y) :
    (e : C(X, Y)).IsWeakHomotopyEquivalence := by
  have inv {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
      Function.LeftInverse (TopCat.zerothHomotopyMap (TopCat.ofHom (e.symm : C(B, A))))
        (TopCat.zerothHomotopyMap (TopCat.ofHom (e : C(A, B)))) := by
    intro a; induction a using ZerothHomotopy.rec with | mk x => ?_
    exact congrArg ZerothHomotopy.mk (e.symm_apply_apply x)
  exact ⟨⟨(inv e).injective, (inv e.symm).surjective⟩,
    fun x n ↦ (e.homotopyGroupMulEquiv (Fin (n + 1)) x).bijective⟩

end ContinuousMap
