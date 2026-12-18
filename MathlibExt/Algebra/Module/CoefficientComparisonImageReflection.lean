import MathlibExt.Algebra.Module.CoefficientComparisonQuotients
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Reflection on the actual original coefficient image

Fix the actual original square \(r f_0=f_1\). The first quotient embeds into the original
observation target through the native kernel lift. The projection square is
\(r\widetilde f_0=\widetilde f_1\pi\), and the second kernel lift is injective.
Consequently, the projection kernel is exactly the kernel of the readout on the actual
first coefficient image. Reflection is tested there, rather than on every element of `B`.

Source: native quotient lifts, their zero-kernel theorem and the first isomorphism theorem.
-/

noncomputable section

namespace LinearMap

universe uR uA uB uC

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)

local notation "π" => (coefficientComparisonProjection f₀ f₁ r h)
local notation "l₀" => (f₀.ker.liftQ f₀ le_rfl)
local notation "l₁" => (f₁.ker.liftQ f₁ le_rfl)

/-- The actual readout intertwines the two native kernel lifts through the original
quotient projection: \(r\widetilde f_0=\widetilde f_1\pi\). -/
theorem coefficientComparisonProjection_lift_square : r.comp l₀ = l₁.comp π := by
  apply LinearMap.ext
  rintro ⟨a⟩
  exact congrArg (fun f => f a) h

/-- The original first kernel lift is injective, by its actual zero kernel. -/
private theorem coefficientComparisonFirstLift_injective : Function.Injective l₀ :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

/-- The original second kernel lift is injective, independently of the readout. -/
private theorem coefficientComparisonSecondLift_injective : Function.Injective l₁ :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

/-- The actual projection kernel is the kernel of the original readout after the first
coefficient embedding: \(\ker\pi=\ker(r\widetilde f_0)\). -/
theorem coefficientComparisonProjection_ker_eq_readout : π.ker = (r.comp l₀).ker := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    change r (l₀ x) = 0
    have hs := congrArg (fun f => f x)
      (coefficientComparisonProjection_lift_square f₀ f₁ r h)
    change r (l₀ x) = l₁ (π x) at hs
    rw [hs, hx, map_zero]
  · intro hx
    change π x = 0
    apply coefficientComparisonSecondLift_injective f₁
    have hs := congrArg (fun f => f x)
      (coefficientComparisonProjection_lift_square f₀ f₁ r h)
    change r (l₀ x) = l₁ (π x) at hs
    rw [← hs, hx, map_zero]

/-- The original first kernel lift lands in the actual first coefficient image. -/
private theorem coefficientComparisonFirstLift_mem_range (x : A ⧸ f₀.ker) : l₀ x ∈ f₀.range := by
  rcases x with ⟨a⟩
  exact ⟨a, rfl⟩

/-- Injectivity of the original quotient projection is exactly zero reflection by the
readout on the original first coefficient image. -/
theorem coefficientComparisonProjection_injective_iff_original_image :
    Function.Injective π ↔ ∀ b : B, b ∈ f₀.range → r b = 0 → b = 0 := by
  constructor
  · intro hp b hb hr
    rcases hb with ⟨a, rfl⟩
    have hπ : π (f₀.ker.mkQ a) = 0 := by
      apply coefficientComparisonSecondLift_injective f₁
      have hs := congrArg (fun f => f (f₀.ker.mkQ a))
        (coefficientComparisonProjection_lift_square f₀ f₁ r h)
      change r (f₀ a) = l₁ (π (f₀.ker.mkQ a)) at hs
      rw [← hs, hr, map_zero]
    have ha := hp (hπ.trans π.map_zero.symm)
    have hl := congrArg l₀ ha
    simpa using hl
  · intro href
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    change x = 0
    apply coefficientComparisonFirstLift_injective f₀
    rw [map_zero]
    apply href (l₀ x) (coefficientComparisonFirstLift_mem_range f₀ x)
    have hs := congrArg (fun f => f x)
      (coefficientComparisonProjection_lift_square f₀ f₁ r h)
    change r (l₀ x) = l₁ (π x) at hs
    rw [hs, hx, map_zero]

end LinearMap
