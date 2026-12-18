import MathlibExt.Algebra.Module.CoefficientComparisonImageReflection

/-!
# The actual original coefficient quotient equivalence from image reflection

Keep the original readout square \(r f_0=f_1\). The actual projection \(\pi\) is already
surjective. If the readout reflects zero on the actual image of `f₀`, the earned image
reflection criterion makes \(\pi\) injective. Native `LinearEquiv.ofBijective` therefore
gives its actual inverse, with no expected quotient isomorphism supplied as a premise.

Both inverse laws keep the original quotient objects. The forward representative readout
remains \(q_0(a)\mapsto q_1(a)\).

Source: original-image zero reflection, quotient representatives and native linear equivalences.
-/

noncomputable section

namespace LinearMap

universe uR uA uB uC

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)
  (href : ∀ b : B, b ∈ f₀.range → r b = 0 → b = 0)

include href in
/-- Reflection on the actual original coefficient image gives a bijective quotient
projection, using its independently earned surjectivity. -/
theorem coefficientComparisonProjection_bijective_of_image_reflection :
    Function.Bijective (coefficientComparisonProjection f₀ f₁ r h) :=
  ⟨(coefficientComparisonProjection_injective_iff_original_image f₀ f₁ r h).2 href,
    coefficientComparisonProjection_surjective f₀ f₁ r h⟩

include href in
/-- The actual original quotient equivalence is the native equivalence of the earned
bijective coefficient projection. -/
def coefficientComparisonProjectionEquiv : A ⧸ f₀.ker ≃ₗ[R] A ⧸ f₁.ker :=
  LinearEquiv.ofBijective (coefficientComparisonProjection f₀ f₁ r h)
    (coefficientComparisonProjection_bijective_of_image_reflection f₀ f₁ r h href)

/-- The forward quotient equivalence is exactly the original coefficient projection. -/
theorem coefficientComparisonProjectionEquiv_apply (x : A ⧸ f₀.ker) :
    coefficientComparisonProjectionEquiv f₀ f₁ r h href x =
      coefficientComparisonProjection f₀ f₁ r h x := rfl

/-- The original representative is retained by the actual quotient equivalence. -/
theorem coefficientComparisonProjectionEquiv_mk (a : A) :
    coefficientComparisonProjectionEquiv f₀ f₁ r h href (f₀.ker.mkQ a) = f₁.ker.mkQ a := rfl

/-- The actual inverse recovers each original first quotient class. -/
theorem coefficientComparisonProjectionEquiv_left_inverse (x : A ⧸ f₀.ker) :
    (coefficientComparisonProjectionEquiv f₀ f₁ r h href).symm
      (coefficientComparisonProjection f₀ f₁ r h x) = x :=
  (coefficientComparisonProjectionEquiv f₀ f₁ r h href).symm_apply_apply x

/-- The original projection of the actual inverse is the original second quotient class. -/
theorem coefficientComparisonProjectionEquiv_right_inverse (x : A ⧸ f₁.ker) :
    coefficientComparisonProjection f₀ f₁ r h
      ((coefficientComparisonProjectionEquiv f₀ f₁ r h href).symm x) = x :=
  (coefficientComparisonProjectionEquiv f₀ f₁ r h href).apply_symm_apply x

end LinearMap
