import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotients from an original linear coefficient comparison

Let `R` be a ring and let `A`, `B`, `C` be `R`-modules with independent carrier universes.
The original observations are `f₀ : A →ₗ[R] B`, `f₁ : A →ₗ[R] C`, and a readout
`r : B →ₗ[R] C` satisfying the actual square `r.comp f₀ = f₁`.

Write \(N_i=\ker f_i\) and \(q_i:A\to A/N_i\). The square earns \(N_0\le N_1\).
The native factor map gives the actual projection
\[
 \pi:A/N_0\longrightarrow A/N_1,\qquad \pi(q_0(a))=q_1(a).
\]
It is surjective by original representatives, and its kernel is the image of `N₁`
in the first quotient. No exactness or faithfulness of `r` is required.

Source: native `Submodule.factor`, `mapQ`, and `ker_mapQ` in
`Mathlib/LinearAlgebra/Quotient/Basic.lean`.
-/

noncomputable section

namespace LinearMap

universe uR uA uB uC

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)

/-- The actual readout square earns the original observation-kernel containment
\(\ker f_0\le\ker f_1\). Source: linear-map composition and zero preservation. -/
theorem coefficientComparisonKernel_le : f₀.ker ≤ f₁.ker := by
  intro a ha
  change f₁ a = 0
  rw [← h]
  change r (f₀ a) = 0
  change f₀ a = 0 at ha
  rw [ha, map_zero]

/-- The actual native quotient projection for the original observations,
\(\pi:A/\ker f_0\to A/\ker f_1\). Source: `Submodule.factor` and the earned containment. -/
def coefficientComparisonProjection : A ⧸ f₀.ker →ₗ[R] A ⧸ f₁.ker :=
  Submodule.factor (coefficientComparisonKernel_le f₀ f₁ r h)

/-- The projection keeps the literal original representative:
\(\pi(q_0(a))=q_1(a)\). Source: native `Submodule.factor_mk`. -/
theorem coefficientComparisonProjection_mk (a : A) :
    coefficientComparisonProjection f₀ f₁ r h (f₀.ker.mkQ a) = f₁.ker.mkQ a := rfl

/-- Every second observation class has its original representative in the first quotient,
so \(\pi\) is surjective. Source: native quotient representatives. -/
theorem coefficientComparisonProjection_surjective :
    Function.Surjective (coefficientComparisonProjection f₀ f₁ r h) := by
  rintro ⟨a⟩
  exact ⟨f₀.ker.mkQ a, rfl⟩

/-- The kernel is exactly the image of the second original observation kernel in the
first quotient: \(\ker\pi=q_0(\ker f_1)\). Source: native `Submodule.ker_mapQ`. -/
theorem coefficientComparisonProjection_ker :
    (coefficientComparisonProjection f₀ f₁ r h).ker = f₁.ker.map f₀.ker.mkQ := by
  unfold coefficientComparisonProjection Submodule.factor
  rw [Submodule.ker_mapQ]
  rfl

/-- The projection intertwines the two original quotient homomorphisms:
\(\pi\circ q_0=q_1\). Source: the native quotient factor characteristic. -/
theorem coefficientComparisonProjection_comp_mkQ :
    (coefficientComparisonProjection f₀ f₁ r h).comp f₀.ker.mkQ = f₁.ker.mkQ := by
  ext a
  rfl

/-- Two readouts satisfying the same original observation square give the same
quotient projection. Source: the factor map depends on its fixed quotient endpoints. -/
theorem coefficientComparisonProjection_independent
    (r' : B →ₗ[R] C) (h' : r'.comp f₀ = f₁) :
    coefficientComparisonProjection f₀ f₁ r h = coefficientComparisonProjection f₀ f₁ r' h' := rfl

end LinearMap
