/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Differential.Basic

/-!
# Differential fields and elementary extensions

A differential field `(F, D)` is a field `F` with a derivation `D : F → F`; Mathlib's class
`Differential F` provides the derivation, with the notation `x′` for `D x`. A differential field
extension `(E, D) ⊇ (F, D)` is a field `E` with `[Differential E]`, `[Algebra F E]` and
`[DifferentialAlgebra F E]`: the derivation of `E` restricts to the one of `F`.

## Main definitions

* `Differential.constants F`: the subfield of constants `{c : F | c′ = 0}`.
* `Differential.IsElementaryGenerator K θ`: `θ` is algebraic over the intermediate field `K`, a
  logarithm of a nonzero element `u` of `K` (`θ′ = u′ / u`), or an exponential of an element `u` of
  `K` (`θ ≠ 0` and `θ′ = θ * u′`).
* `Differential.IsElementaryExtension F E`: `E` is reached from `F` by a finite tower of
  intermediate fields, each closed under the derivation and obtained from the previous one by
  adjoining an elementary generator.
* `Differential.HasElementaryAntiderivative f`: some elementary extension `E` of `F` with the same
  constants contains a `g` with `g′ = f`.

## Main results

* `Differential.range_algebraMap_rat_le_constants`: in characteristic `0`, the constants contain
  `ℚ`.
* `Differential.map_constants_eq_iff_containConstants`: an extension has the same constants as `F`
  exactly when every constant of the extension lies in `F`.
* `Differential.isElementaryExtension_of_finiteDimensional`: in characteristic `0`, a
  finite-dimensional differential field extension is elementary.

## Implementation notes

* The chain `F = F₀ ⊆ F₁ ⊆ ⋯ ⊆ Fₘ = E` is a family `K : Fin (m + 1) → IntermediateField F E` with
  `K 0 = ⊥` and `K (Fin.last m) = ⊤`, and `Fᵢ = Fᵢ₋₁(θᵢ)` is written
  `K i.succ = K i.castSucc ⊔ F⟮θ⟯`, the smallest intermediate field containing `K i.castSucc`
  and `θ`.
* "`C_E = C_F`" is `(constants F).map (algebraMap F E) = constants E`.
  `map_constants_eq_iff_containConstants` shows that, for a differential field extension, this is
  Mathlib's `Differential.ContainConstants F E`.
* The definitions take fields of any characteristic; the page and Rosenlicht's theorem take
  characteristic `0`, which `range_algebraMap_rat_le_constants` assumes.
* `HasElementaryAntiderivative` quantifies over extension fields in the universe of `F`. An
  elementary extension is generated over `F` by finitely many elements, so it is isomorphic to an
  extension in that universe.
* Mathlib's `IsLiouville F K` (`Mathlib/FieldTheory/Differential/Liouville.lean`) states that every
  `a ∈ F` written as `∑ cᵢ * logDeriv uᵢ + v′`, with constants `cᵢ ∈ F` and `uᵢ, v ∈ K`, can be
  written so with `uᵢ, v ∈ F`; `isLiouville_of_finiteDimensional` proves it for finite-dimensional
  `K` over `F` of characteristic `0`. Rosenlicht's theorem concludes such a representation, with
  `uᵢ, v ∈ F`, of an `f ∈ F` with an elementary antiderivative in the sense of
  `HasElementaryAntiderivative`. This module proves neither that theorem nor its converse.

## References

* M. Rosenlicht, "Liouville's theorem on functions with elementary integrals", *Pacific Journal of
  Mathematics* 24 (1968), 153–161, read in the PDF on the Mathematical Sciences Publishers web
  site: the subfield of constants, logarithms and exponentials (p. 153), elementary differential
  extension fields (pp. 153–154), extensions with the same field of constants (p. 155) and the
  theorem (pp. 157–158).
-/

@[expose] public section

open scoped Differential
open IntermediateField

universe u

namespace Differential

section Constants

variable (F : Type*) [Field F] [Differential F]

/-- **Field of constants.** For a differential field $(F, D)$, the field of constants is
$C_F = \ker D = \{c \in F : D(c) = 0\}$, as a subfield of $F$.

Source: introduced here, for the subfield of constants of M. Rosenlicht, "Liouville's theorem on
functions with elementary integrals", *Pacific Journal of Mathematics* 24 (1968), 153–161, read in
the PDF on the Mathematical Sciences Publishers web site: p. 153. -/
def constants : Subfield F where
  carrier := {x | x′ = 0}
  zero_mem' := map_zero _
  one_mem' := Derivation.map_one_eq_zero _
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

variable {F} in
@[simp]
theorem mem_constants {x : F} : x ∈ constants F ↔ x′ = 0 := Iff.rfl

/-- **The constants contain the rational numbers.** For a differential field $(F, D)$ of
characteristic $0$, the image of $\mathbb{Q}$ in $F$ is contained in the field of constants $C_F$.

Source: derived here, for the subfield of constants of M. Rosenlicht, "Liouville's theorem on
functions with elementary integrals", *Pacific Journal of Mathematics* 24 (1968), 153–161, read in
the PDF on the Mathematical Sciences Publishers web site: p. 153. -/
theorem range_algebraMap_rat_le_constants [CharZero F] :
    (algebraMap ℚ F).fieldRange ≤ constants F := by
  rintro _ ⟨q, rfl⟩
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

end Constants

section Elementary

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Differential E]

/-- **Elementary generator.** Let $(E, D)$ be a differential field, $F$ a subfield of $E$ and $K$ an
intermediate field of $E / F$. An element $\theta \in E$ is an elementary generator over $K$ if
$\theta$ is algebraic over $K$, or $D(\theta) = D(u)/u$ for some nonzero $u \in K$ (a logarithm of
$u$), or $\theta \neq 0$ and $D(\theta) = \theta\, D(u)$ for some $u \in K$ (an exponential of $u$).

Source: introduced here, for the elements adjoined in the elementary differential extension fields
of M. Rosenlicht, "Liouville's theorem on functions with elementary integrals", *Pacific Journal of
Mathematics* 24 (1968), 153–161, read in the PDF on the Mathematical Sciences Publishers web site:
pp. 153–154, with logarithms and exponentials on p. 153. -/
def IsElementaryGenerator (K : IntermediateField F E) (θ : E) : Prop :=
  IsAlgebraic K θ ∨ (∃ u ∈ K, u ≠ 0 ∧ θ′ = u′ / u) ∨ ∃ u ∈ K, θ ≠ 0 ∧ θ′ = θ * u′

variable (F E) in
/-- **Elementary extension.** Let $(F, D)$ be a differential field and $(E, D) \supseteq (F, D)$ a
differential field extension. Then $E$ is an elementary extension of $F$ if there is a finite chain
of intermediate fields $F = F_0 \subseteq F_1 \subseteq \cdots \subseteq F_m = E$, each closed under
$D$, such that for each $1 \le i \le m$, $F_i = F_{i-1}(\theta_i)$ for some $\theta_i \in E$ that is
algebraic over $F_{i-1}$, or satisfies $D(\theta_i) = D(u)/u$ for some nonzero $u \in F_{i-1}$, or
satisfies $\theta_i \neq 0$ and $D(\theta_i) = \theta_i\, D(u)$ for some $u \in F_{i-1}$.

Source: introduced here, for the elementary differential extension fields of M. Rosenlicht,
"Liouville's theorem on functions with elementary integrals", *Pacific Journal of Mathematics* 24
(1968), 153–161, read in the PDF on the Mathematical Sciences Publishers web site: pp. 153–154. -/
def IsElementaryExtension [Differential F] [DifferentialAlgebra F E] : Prop :=
  ∃ (m : ℕ) (K : Fin (m + 1) → IntermediateField F E), K 0 = ⊥ ∧ K (Fin.last m) = ⊤ ∧
    (∀ i, ∀ x ∈ K i, x′ ∈ K i) ∧
    ∀ i : Fin m, ∃ θ : E, IsElementaryGenerator (K i.castSucc) θ ∧ K i.succ = K i.castSucc ⊔ F⟮θ⟯

/-- **Same field of constants.** Let $(F, D)$ be a differential field and $(E, D) \supseteq (F, D)$
a differential field extension. Then $C_E = C_F$, that is, the image of $C_F$ in $E$ is $C_E$, if
and only if every constant of $E$ lies in the image of $F$.

Source: derived here, for the extensions with the same field of constants of M. Rosenlicht,
"Liouville's theorem on functions with elementary integrals", *Pacific Journal of Mathematics* 24
(1968), 153–161, read in the PDF on the Mathematical Sciences Publishers web site: p. 155. -/
theorem map_constants_eq_iff_containConstants [Differential F] [DifferentialAlgebra F E] :
    (constants F).map (algebraMap F E) = constants E ↔ ContainConstants F E := by
  constructor
  · intro h
    refine ⟨fun {x} hx => ?_⟩
    have hx' : x ∈ (constants F).map (algebraMap F E) := h ▸ hx
    obtain ⟨a, -, rfl⟩ := Subfield.mem_map.mp hx'
    exact ⟨a, rfl⟩
  · intro h
    ext x
    rw [Subfield.mem_map, mem_constants]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [deriv_algebraMap, mem_constants.mp ha, map_zero]
    · intro hx
      obtain ⟨a, rfl⟩ := mem_range_of_deriv_eq_zero F hx
      refine ⟨a, ?_, rfl⟩
      rw [mem_constants]
      apply (algebraMap F E).injective
      rw [map_zero, ← deriv_algebraMap, hx]

-- The trivial tower: `E` adjoins nothing to `F` when `F → E` is onto.
private theorem isElementaryExtension_of_bot_eq_top [Differential F] [DifferentialAlgebra F E]
    (h : (⊥ : IntermediateField F E) = ⊤) : IsElementaryExtension F E :=
  ⟨0, fun _ => ⊤, h.symm, rfl, fun _ _ _ => mem_top, fun i => i.elim0⟩

-- The intermediate field `⊥`, the image of `F`, is closed under the derivation.
private theorem deriv_mem_bot [Differential F] [DifferentialAlgebra F E] {x : E}
    (hx : x ∈ (⊥ : IntermediateField F E)) : x′ ∈ (⊥ : IntermediateField F E) := by
  obtain ⟨a, rfl⟩ := mem_bot.mp hx
  rw [deriv_algebraMap]
  exact IntermediateField.algebraMap_mem _ _

/-- **Finite extensions are elementary.** Let $(F, D)$ be a differential field of characteristic
$0$ and $(E, D) \supseteq (F, D)$ a differential field extension with $E$ finite-dimensional over
$F$. Then $(E, D)$ is an elementary extension of $(F, D)$.

Source: derived here, from the primitive element theorem, for the elementary differential extension
fields of M. Rosenlicht, "Liouville's theorem on functions with elementary integrals", *Pacific
Journal of Mathematics* 24 (1968), 153–161, read in the PDF on the Mathematical Sciences Publishers
web site: pp. 153–154. -/
theorem isElementaryExtension_of_finiteDimensional [Differential F] [DifferentialAlgebra F E]
    [CharZero F] [FiniteDimensional F E] : IsElementaryExtension F E := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F E
  refine ⟨1, ![⊥, ⊤], rfl, rfl, fun i x hx => ?_, fun i => ⟨θ, ?_, ?_⟩⟩
  · fin_cases i
    · exact deriv_mem_bot hx
    · exact mem_top
  · fin_cases i
    exact Or.inl ((IsAlgebraic.of_finite F θ).tower_top _)
  · fin_cases i
    change (⊤ : IntermediateField F E) = ⊥ ⊔ F⟮θ⟯
    rw [bot_sup_eq, hθ]

end Elementary

section Antiderivative

/-- **Elementary antiderivative.** Let $(F, D)$ be a differential field and $f \in F$. Then $f$ has
an elementary antiderivative over $(F, D)$ if there are an elementary extension
$(E, D) \supseteq (F, D)$ with $C_E = C_F$ and an element $g \in E$ with $D(g) = f$.

Source: introduced here, for the hypothesis of the theorem of M. Rosenlicht, "Liouville's theorem on
functions with elementary integrals", *Pacific Journal of Mathematics* 24 (1968), 153–161, read in
the PDF on the Mathematical Sciences Publishers web site: p. 157, which is stated there for $F$ of
characteristic $0$. -/
def HasElementaryAntiderivative {F : Type u} [Field F] [Differential F] (f : F) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Differential E) (_ : Algebra F E)
    (_ : DifferentialAlgebra F E), IsElementaryExtension F E ∧
      (constants F).map (algebraMap F E) = constants E ∧ ∃ g : E, g′ = algebraMap F E f

-- A derivative `g′` has the elementary antiderivative `g`, in `F` itself.
theorem hasElementaryAntiderivative_deriv {F : Type u} [Field F] [Differential F] (g : F) :
    HasElementaryAntiderivative g′ :=
  ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    isElementaryExtension_of_bot_eq_top (Subsingleton.elim _ _),
    map_constants_eq_iff_containConstants.mpr inferInstance, g, rfl⟩

end Antiderivative

end Differential
