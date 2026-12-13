/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic

/-!
# Presenting divisible abelian groups by rational summands
-/

@[expose] public noncomputable section
namespace AddCommGroup.RationalPresentation
universe u
variable {G : Type u} [AddCommGroup G]

/-- **Every element of a divisible abelian group is the value at one of a rational line.**
For a divisible abelian group $G$ and $x\in G$, there is an additive homomorphism
$f:\mathbb Q\to G$ with $f(1)=x$. The homomorphism need not be unique.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the quotient presentation. The marked extension
of each element is derived here. -/
lemma exists_line [DivisibleBy G ℤ] (x : G) : ∃ f : ℚ →+ G, f 1 = x := by
  obtain ⟨f, h⟩ := (Module.Baer.of_divisible G).extension_property_addMonoidHom
    (Int.castAddHom ℚ) (Int.cast_injective (α := ℚ)) (zmultiplesHom G x)
  exact ⟨f, by simpa [zmultiplesHom_apply] using DFunLike.congr_fun h (1 : ℤ)⟩

/-- **The rational-summand evaluation map.** Index one copy of $\mathbb Q$ by each additive
homomorphism $f:\mathbb Q\to G$. The map from the direct sum to $G$ sends a finitely supported
family $(q_f)_f$ to $\sum_f f(q_f)$. In particular its restriction to the $f$-summand is $f$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for a presentation by rational summands. This particular
indexing and map are derived here. -/
def evaluation (G : Type*) [AddCommGroup G] : ((ℚ →+ G) →₀ ℚ) →+ G := Finsupp.liftAddHom id

lemma evaluation_single (f : ℚ →+ G) (q : ℚ) : evaluation G (.single f q) = f q :=
  Finsupp.liftAddHom_apply_single _ _ _

private lemma vector_divisible (V : Type*) [AddCommGroup V] [Module ℚ V] :
    Nonempty (DivisibleBy V ℤ) := by
  refine ⟨divisibleByOfSMulRightSurj V ℤ fun {n} hn => ?_⟩
  simpa only [Int.cast_smul_eq_zsmul] using
    ((isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).smul_bijective (β := V)).2

lemma divisible_of_surjection {ι : Type*} (π : (ι →₀ ℚ) →+ G) (hπ : Function.Surjective π) :
    Nonempty (DivisibleBy G ℤ) := by
  let _ := (vector_divisible (ι →₀ ℚ)).some
  exact ⟨hπ.divisibleBy π (fun x n => π.map_zsmul n x)⟩

/-- **The canonical rational-summand map is onto exactly for divisible groups.**
For an abelian group $G$, the sum of the maps $\mathbb Q\to G$ on their respective summands
is surjective if and only if multiplication by every nonzero integer on $G$ is surjective.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for some direct sum. The criterion for when the evaluation
map is surjective is derived here. -/
theorem evaluation_onto : Function.Surjective (evaluation G) ↔ Nonempty (DivisibleBy G ℤ) := by
  refine ⟨divisible_of_surjection _, fun ⟨_⟩ x => ?_⟩
  obtain ⟨f, hf⟩ := exists_line x
  exact ⟨.single f 1, (evaluation_single f 1).trans hf⟩

/-- **An abelian group is divisible exactly when it is a quotient of a direct sum of rationals.**
An abelian group $G$ is divisible if and only if there are an index set $I$ and a subgroup $N$
of the additive direct sum $\bigoplus_I\mathbb Q$ such that its quotient by $N$ is additively
isomorphic to $G$. No rational vector-space structure on $G$ is assumed.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320. -/
theorem divisible_iff_quotient : Nonempty (DivisibleBy G ℤ) ↔
    ∃ (ι : Type u) (N : AddSubgroup (ι →₀ ℚ)), Nonempty (((ι →₀ ℚ) ⧸ N) ≃+ G) := by
  constructor
  · intro h
    exact ⟨ℚ →+ G, (evaluation G).ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective _
      (evaluation_onto.mpr h)⟩⟩
  · rintro ⟨ι, N, ⟨e⟩⟩
    exact divisible_of_surjection (e.toAddMonoidHom.comp (QuotientAddGroup.mk' N))
      (e.surjective.comp (QuotientAddGroup.mk'_surjective N))

end AddCommGroup.RationalPresentation
