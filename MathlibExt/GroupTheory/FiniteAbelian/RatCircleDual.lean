/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Homomorphisms from a finite abelian group to `ℚ/ℤ`

For a finite abelian group `X`, the group `X →+ AddCircle (1 : ℚ)` of homomorphisms to
`ℚ/ℤ` has at most `Nat.card X` elements (`AddCircle.natCard_addMonoidHom_le`), and it is finite
(the instance `AddCircle.finite_addMonoidHom`), as its elements take values in the
`Nat.card X`-torsion of `ℚ/ℤ`, which is finite (`AddCircle.finite_torsion`). The bound alone
does not give finiteness, since `Nat.card` is `0` on an infinite type.

The proof of the bound embeds `ℚ/ℤ` into `ℝ/ℤ` and then into the unit circle of `ℂ` through
`AddCircle.toCircle`, which turns each homomorphism `X →+ ℚ/ℤ` into a complex additive
character of `X`, injectively; Mathlib's `AddChar.card_eq` counts those characters.

This is the counting step behind the right kernel of the Cassels–Tate pairing (J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., Chapter I, Theorem 6.13(a) (p. 82) and its proof
(p. 88); printed page numbers): an injection of a finite group into the `ℚ/ℤ`-dual of another
bounds its order by the order of the other.
-/

set_option autoImplicit false

namespace AddCircle

/-- **Homomorphisms from a finite abelian group to $\mathbb{Q}/\mathbb{Z}$.** If $X$ is a
finite abelian group, the group of additive homomorphisms from $X$ to $\mathbb{Q}/\mathbb{Z}$,
realized as `AddCircle (1 : ℚ)`, has at most as many elements as $X$:
$\# \operatorname{Hom}(X, \mathbb{Q}/\mathbb{Z}) \le \# X$, both counted with `Nat.card`. -/
public theorem natCard_addMonoidHom_le (X : Type*) [AddCommGroup X] [Finite X] :
    Nat.card (X →+ AddCircle (1 : ℚ)) ≤ Nat.card X := by
  classical
  have := Fintype.ofFinite X
  -- The inclusion `ℚ/ℤ → ℝ/ℤ` induced by `ℚ → ℝ`.
  let ι : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
      (Rat.castHom ℝ).toAddMonoidHom (by
        rintro _ ⟨k, rfl⟩
        exact ⟨k, by simp⟩)
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      have h1 : ((q : ℝ) : AddCircle (1 : ℝ)) = 0 := hx
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
      exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨k, by
        have : ((k : ℚ) : ℝ) = (q : ℝ) := by simpa using hk
        simpa using (Rat.cast_injective this)⟩
  -- Each homomorphism to `ℚ/ℤ` gives a complex additive character.
  let Φ : (X →+ AddCircle (1 : ℚ)) → AddChar X ℂ := fun f =>
    { toFun := fun x => ((ι (f x)).toCircle : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by simp [AddCircle.toCircle_add] }
  have hΦ : Function.Injective Φ := by
    intro f g h
    ext x
    have hx : ((ι (f x)).toCircle : ℂ) = ((ι (g x)).toCircle : ℂ) :=
      congrArg (fun χ : AddChar X ℂ => χ x) h
    exact hι (AddCircle.injective_toCircle one_ne_zero (Circle.coe_inj.mp hx))
  calc Nat.card (X →+ AddCircle (1 : ℚ)) ≤ Nat.card (AddChar X ℂ) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = Nat.card X := by
        rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

/-- **Homomorphisms from a finite abelian group to $\mathbb{Q}/\mathbb{Z}$ form a finite
group.** If $X$ is a finite abelian group, the group of additive homomorphisms from $X$ to
$\mathbb{Q}/\mathbb{Z}$, realized as `AddCircle (1 : ℚ)`, is finite: each of them takes values in
the $n$-torsion of $\mathbb{Q}/\mathbb{Z}$, where $n = \# X$, and that torsion is finite. -/
public instance finite_addMonoidHom {X : Type*} [AddCommGroup X] [Finite X] :
    Finite (X →+ AddCircle (1 : ℚ)) := by
  have hn : 0 < Nat.card X := Nat.card_pos
  have hT := (AddCircle.finite_torsion (1 : ℚ) hn).to_subtype
  refine Finite.of_injective
    (fun f : X →+ AddCircle (1 : ℚ) => fun y =>
      (⟨f y, by simp [← map_nsmul, card_nsmul_eq_zero']⟩ :
        {u : AddCircle (1 : ℚ) | Nat.card X • u = 0})) ?_
  intro f g h
  ext y
  exact congrArg Subtype.val (congrFun h y)

end AddCircle
