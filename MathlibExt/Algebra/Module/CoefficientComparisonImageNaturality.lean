import MathlibExt.Algebra.Module.CoefficientComparisonImageReflection
import MathlibExt.Algebra.Module.CoefficientComparisonNaturality

/-!
# Original coefficient image and lost-kernel naturality

The native first isomorphism theorem identifies \(A/\ker f_0\) with the actual image of
`f₀`. The original readout square identifies its projection kernel with the readout kernel
inside that image, without assuming an image or kernel comparison isomorphism.

An actual coefficient-observation square gives the map on original images. The two readout
squares imply its compatibility with the readout only on the actual coefficient image;
no global readout naturality square is needed. The resulting lost-image maps commute with
the canonical lost-class identifications.

Source: native `LinearMap.quotKerEquivRange`, subtype images and the original model squares.
-/

noncomputable section

namespace LinearMap

universe uR uA uA' uB uB' uC uC'

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)

local notation "π" => (coefficientComparisonProjection f₀ f₁ r h)

/-- The original image readout is restriction of the actual readout map to the actual
first coefficient image. -/
def coefficientComparisonImageReadout : f₀.range →ₗ[R] C := r.comp f₀.range.subtype

/-- The native first-isomorphism image of an original quotient class has the same
original readout as the projection followed by the second kernel lift. -/
theorem coefficientComparisonImageReadout_apply (x : A ⧸ f₀.ker) :
    coefficientComparisonImageReadout f₀ r (f₀.quotKerEquivRange x) =
      f₁.ker.liftQ f₁ le_rfl (π x) := by
  rcases x with ⟨a⟩
  change r (f₀ a) = f₁ a
  exact congrArg (fun f => f a) h

/-- The actual lost original quotient kernel identifies with the readout kernel in the
actual first coefficient image, through the native first-isomorphism equivalence. -/
def coefficientComparisonLostImageEquiv :
    π.ker ≃ₗ[R] (coefficientComparisonImageReadout f₀ r).ker where
  toFun x := ⟨f₀.quotKerEquivRange x.val, by
    change coefficientComparisonImageReadout f₀ r (f₀.quotKerEquivRange x.val) = 0
    rw [coefficientComparisonImageReadout_apply f₀ f₁ r h x.val, x.property, map_zero]⟩
  invFun y := ⟨f₀.quotKerEquivRange.symm y.val, by
    apply LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot f₁.ker f₁ le_rfl le_rfl)
    have hs := coefficientComparisonImageReadout_apply f₀ f₁ r h
      (f₀.quotKerEquivRange.symm y.val)
    rw [f₀.quotKerEquivRange.apply_symm_apply, y.property] at hs
    change f₁.ker.liftQ f₁ le_rfl (π (f₀.quotKerEquivRange.symm y.val)) =
      f₁.ker.liftQ f₁ le_rfl 0
    rw [← hs, map_zero]⟩
  left_inv x := Subtype.ext (f₀.quotKerEquivRange.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f₀.quotKerEquivRange.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (f₀.quotKerEquivRange.map_add x.val y.val)
  map_smul' c x := Subtype.ext (f₀.quotKerEquivRange.map_smul c x.val)

section OriginalModelSquares

variable {A' : Type uA'} [AddCommGroup A'] [Module R A']
  {B' : Type uB'} [AddCommGroup B'] [Module R B']
  {C' : Type uC'} [AddCommGroup C'] [Module R C']
  (f₀' : A' →ₗ[R] B') (f₁' : A' →ₗ[R] C') (r' : B' →ₗ[R] C') (h' : r'.comp f₀' = f₁')
  (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
  (h₀ : f₀'.comp τ = β.comp f₀) (h₁ : f₁'.comp τ = γ.comp f₁)

include h₀ in
/-- The actual observation map sends the original first image to the target first
image, by the original coefficient square. -/
def coefficientComparisonImageMap : f₀.range →ₗ[R] f₀'.range where
  toFun b := ⟨β b, by
    rcases b.property with ⟨a, ha⟩
    refine ⟨τ a, ?_⟩
    have hs := congrArg (fun f => f a) h₀
    change f₀' (τ a) = β (f₀ a) at hs
    exact hs.trans (congrArg β ha)⟩
  map_add' b c := Subtype.ext (β.map_add b c)
  map_smul' c b := Subtype.ext (β.map_smul c b)

/-- The native first-isomorphism maps commute with the actual observation quotient map. -/
theorem coefficientComparisonImageMap_quotient :
    f₀'.quotKerEquivRange.toLinearMap.comp
        (coefficientObservationQuotientMap f₀ f₀' τ β h₀) =
      (coefficientComparisonImageMap f₀ f₀' τ β h₀).comp f₀.quotKerEquivRange.toLinearMap := by
  apply LinearMap.ext
  rintro ⟨a⟩
  apply Subtype.ext
  exact congrArg (fun f => f a) h₀

include h h' h₀ h₁ in
/-- The actual readout naturality equation is earned on the original coefficient image,
without a global equation on the whole observation module. -/
theorem coefficientComparisonReadout_on_image (b : f₀.range) :
    r' (β b) = γ (r b) := by
  rcases b.property with ⟨a, ha⟩
  have hbase := congrArg (fun f => f a) h
  have htarget := congrArg (fun f => f (τ a)) h'
  have hleft := congrArg (fun f => f a) h₀
  have hright := congrArg (fun f => f a) h₁
  change r (f₀ a) = f₁ a at hbase
  change r' (f₀' (τ a)) = f₁' (τ a) at htarget
  change f₀' (τ a) = β (f₀ a) at hleft
  change f₁' (τ a) = γ (f₁ a) at hright
  change r' (β b.val) = γ (r b.val)
  rw [← ha, ← hleft, htarget, hright, ← hbase]

include h h' h₁ in
/-- The original image map sends the actual source image-readout kernel into the actual
target image-readout kernel. -/
def coefficientComparisonLostImageMap :
    (coefficientComparisonImageReadout f₀ r).ker →ₗ[R]
      (coefficientComparisonImageReadout f₀' r').ker where
  toFun b := ⟨coefficientComparisonImageMap f₀ f₀' τ β h₀ b.val, by
    have hs := coefficientComparisonReadout_on_image f₀ f₁ r h f₀' f₁' r' h' τ β γ h₀ h₁ b.val
    change r' (β b.val.val) = 0
    have hb : r b.val.val = 0 := b.property
    rw [hs, hb, map_zero]⟩
  map_add' b c := Subtype.ext ((coefficientComparisonImageMap f₀ f₀' τ β h₀).map_add b.val c.val)
  map_smul' c b := Subtype.ext ((coefficientComparisonImageMap f₀ f₀' τ β h₀).map_smul c b.val)

/-- The actual lost-class kernel map commutes with its canonical original-image
identifications, by the original observation square. -/
theorem coefficientComparisonLostImageEquiv_naturality :
    (coefficientComparisonLostImageEquiv f₀' f₁' r' h').toLinearMap.comp
        (coefficientComparisonKernelMap f₀ f₁ r h f₀' f₁' r' h' τ β γ h₀ h₁) =
      (coefficientComparisonLostImageMap f₀ f₁ r h f₀' f₁' r' h' τ β γ h₀ h₁).comp
        (coefficientComparisonLostImageEquiv f₀ f₁ r h).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f => f x.val) (coefficientComparisonImageMap_quotient f₀ f₀' τ β h₀)

end OriginalModelSquares

end LinearMap
