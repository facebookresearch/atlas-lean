import MathlibExt.Algebra.Homology.ShortComplex.SnakeOriginalChartCompatibility

/-!
# Naturality of original kernel and cokernel coordinates for native snake maps

An actual native snake map `F : S ⟶ S'` has its original two middle squares. The original
kernel coordinate \(k\) and target cokernel coordinate \(p\) satisfy their actual zero
equations. Those middle squares earn the transported zero equations. Native kernel lifts
and cokernel descents then commute with the actual outer-row maps.

Combining these earned coordinate squares with native connecting-map naturality gives
the original-coordinate naturality formula. No equality of connecting maps, invertible
chart or exact-functor preservation is an additional premise.

Source: native kernel/cokernel universality and `SnakeInput.naturality_δ`.
-/

noncomputable section

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {S S' : SnakeInput C} (F : S ⟶ S') {U V : C}

/-- The original middle square transports the original kernel-coordinate zero equation. -/
theorem originalKernelCondition_map (k : U ⟶ S.L₁.X₃) (hk : k ≫ S.v₁₂.τ₃ = 0) :
    (k ≫ F.f₁.τ₃) ≫ S'.v₁₂.τ₃ = 0 := by
  have hm := congrArg (fun f => f.τ₃) F.comm₁₂
  change F.f₁.τ₃ ≫ S'.v₁₂.τ₃ = S.v₁₂.τ₃ ≫ F.f₂.τ₃ at hm
  rw [Category.assoc, hm, ← Category.assoc, hk, zero_comp]

/-- The original middle square transports the target cokernel-coordinate zero equation. -/
theorem originalCokernelCondition_map (p : S'.L₂.X₁ ⟶ V) (hp : S'.v₁₂.τ₁ ≫ p = 0) :
    S.v₁₂.τ₁ ≫ (F.f₂.τ₁ ≫ p) = 0 := by
  have hm := congrArg (fun f => f.τ₁) F.comm₁₂
  change F.f₁.τ₁ ≫ S'.v₁₂.τ₁ = S.v₁₂.τ₁ ≫ F.f₂.τ₁ at hm
  rw [← Category.assoc, ← hm, Category.assoc, hp, comp_zero]

/-- The original kernel-coordinate lift commutes with the actual native snake map. -/
theorem originalKernelLift_naturality (k : U ⟶ S.L₁.X₃) (hk : k ≫ S.v₁₂.τ₃ = 0) :
    (S.h₀τ₃.lift' k hk).val ≫ F.f₀.τ₃ =
      (S'.h₀τ₃.lift' (k ≫ F.f₁.τ₃) (originalKernelCondition_map F k hk)).val := by
  have hm := congrArg (fun f => f.τ₃) F.comm₀₁
  change F.f₀.τ₃ ≫ S'.v₀₁.τ₃ = S.v₀₁.τ₃ ≫ F.f₁.τ₃ at hm
  apply (cancel_mono S'.v₀₁.τ₃).1
  calc
    ((S.h₀τ₃.lift' k hk).val ≫ F.f₀.τ₃) ≫ S'.v₀₁.τ₃ =
        (S.h₀τ₃.lift' k hk).val ≫ (S.v₀₁.τ₃ ≫ F.f₁.τ₃) := by
      rw [Category.assoc, hm]
    _ = ((S.h₀τ₃.lift' k hk).val ≫ S.v₀₁.τ₃) ≫ F.f₁.τ₃ :=
      (Category.assoc _ _ _).symm
    _ = k ≫ F.f₁.τ₃ := by rw [(S.h₀τ₃.lift' k hk).property]
    _ = (S'.h₀τ₃.lift' (k ≫ F.f₁.τ₃)
        (originalKernelCondition_map F k hk)).val ≫ S'.v₀₁.τ₃ :=
      (S'.h₀τ₃.lift' (k ≫ F.f₁.τ₃) (originalKernelCondition_map F k hk)).property.symm

/-- The original cokernel-coordinate descent commutes with the actual native snake map. -/
theorem originalCokernelDesc_naturality (p : S'.L₂.X₁ ⟶ V) (hp : S'.v₁₂.τ₁ ≫ p = 0) :
    F.f₃.τ₁ ≫ (S'.h₃τ₁.desc' p hp).val =
      (S.h₃τ₁.desc' (F.f₂.τ₁ ≫ p) (originalCokernelCondition_map F p hp)).val := by
  have hm := congrArg (fun f => f.τ₁) F.comm₂₃
  change F.f₂.τ₁ ≫ S'.v₂₃.τ₁ = S.v₂₃.τ₁ ≫ F.f₃.τ₁ at hm
  apply (cancel_epi S.v₂₃.τ₁).1
  calc
    S.v₂₃.τ₁ ≫ (F.f₃.τ₁ ≫ (S'.h₃τ₁.desc' p hp).val) =
        (F.f₂.τ₁ ≫ S'.v₂₃.τ₁) ≫ (S'.h₃τ₁.desc' p hp).val := by
      rw [← Category.assoc, ← hm]
    _ = F.f₂.τ₁ ≫ (S'.v₂₃.τ₁ ≫ (S'.h₃τ₁.desc' p hp).val) := Category.assoc _ _ _
    _ = F.f₂.τ₁ ≫ p := by rw [(S'.h₃τ₁.desc' p hp).property]
    _ = S.v₂₃.τ₁ ≫ (S.h₃τ₁.desc' (F.f₂.τ₁ ≫ p)
        (originalCokernelCondition_map F p hp)).val :=
      (S.h₃τ₁.desc' (F.f₂.τ₁ ≫ p) (originalCokernelCondition_map F p hp)).property.symm

/-- The connecting-map naturality square holds in the actual original kernel/cokernel
coordinates, whose transported conditions were earned from the original middle square. -/
theorem originalCoordinate_δ_naturality
    (k : U ⟶ S.L₁.X₃) (hk : k ≫ S.v₁₂.τ₃ = 0)
    (p : S'.L₂.X₁ ⟶ V) (hp : S'.v₁₂.τ₁ ≫ p = 0) :
    (S.h₀τ₃.lift' k hk).val ≫ S.δ ≫
        (S.h₃τ₁.desc' (F.f₂.τ₁ ≫ p) (originalCokernelCondition_map F p hp)).val =
      (S'.h₀τ₃.lift' (k ≫ F.f₁.τ₃) (originalKernelCondition_map F k hk)).val ≫
        S'.δ ≫ (S'.h₃τ₁.desc' p hp).val := by
  rw [← originalCokernelDesc_naturality F p hp]
  have hδ := naturality_δ F
  have hc := congrArg (fun f => (S.h₀τ₃.lift' k hk).val ≫ f ≫
    (S'.h₃τ₁.desc' p hp).val) hδ
  have hm := congrArg (fun f => f ≫ S'.δ ≫ (S'.h₃τ₁.desc' p hp).val)
    (originalKernelLift_naturality F k hk)
  have hc' : (S.h₀τ₃.lift' k hk).val ≫ S.δ ≫ F.f₃.τ₁ ≫
      (S'.h₃τ₁.desc' p hp).val =
      ((S.h₀τ₃.lift' k hk).val ≫ F.f₀.τ₃) ≫ S'.δ ≫ (S'.h₃τ₁.desc' p hp).val := by
    simpa only [Category.assoc] using hc
  exact hc'.trans (by simpa only [Category.assoc] using hm)

end CategoryTheory.ShortComplex.SnakeInput
