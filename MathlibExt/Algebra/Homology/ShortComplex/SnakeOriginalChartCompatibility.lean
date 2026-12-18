import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# Native snake connecting maps in original kernel and cokernel coordinates

Let `S` be an actual native snake input in an abelian category. Original coordinates are
maps \(k:U\to S.L_1.X_3\) and \(p:S.L_2.X_1\to V\), with the actual kernel and cokernel
equations \(k v_{12,3}=0\) and \(v_{12,1}p=0\). Native fork/cofork universality gives
the map into the chosen kernel row and the map out of the chosen cokernel row.

An original middle lift \(x_2\) and original left lift \(x_1\) satisfy
\(x_2g_1=k\) and \(x_1f_2=x_2v_{12,2}\). The native connecting-map characteristic then
gives the exact coordinate formula
\[
 \iota_k\gg\delta_S\gg\pi_p=x_1\gg p.
\]
Neither chart invertibility nor the desired connecting equality is an input. This is the
universal-property step needed to compare original coefficient connecting classes with
the chosen native snake map.

Source: native `KernelFork.IsLimit.lift'`, `CokernelCofork.IsColimit.desc'` and
`SnakeInput.δ_eq` in the canonical Mathlib kernel/cokernel and snake APIs.
-/

noncomputable section

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (S : SnakeInput C) {U V : C}
  (k : U ⟶ S.L₁.X₃) (hk : k ≫ S.v₁₂.τ₃ = 0)
  (p : S.L₂.X₁ ⟶ V) (hp : S.v₁₂.τ₁ ≫ p = 0)

/-- The original two lifting equations earn the exact native connecting formula after
the kernel lift and cokernel descent selected by the actual universal properties. -/
theorem originalKernelLift_cokernelDesc_δ
    (x₂ : U ⟶ S.L₁.X₂) (x₁ : U ⟶ S.L₂.X₁)
    (h₂ : x₂ ≫ S.L₁.g = k) (h₁ : x₁ ≫ S.L₂.f = x₂ ≫ S.v₁₂.τ₂) :
    (S.h₀τ₃.lift' k hk).val ≫ S.δ ≫ (S.h₃τ₁.desc' p hp).val = x₁ ≫ p := by
  have hδ : (S.h₀τ₃.lift' k hk).val ≫ S.δ = x₁ ≫ S.v₂₃.τ₁ :=
    S.δ_eq (S.h₀τ₃.lift' k hk).val x₂ x₁
      (h₂.trans (S.h₀τ₃.lift' k hk).property.symm) h₁
  calc
    (S.h₀τ₃.lift' k hk).val ≫ S.δ ≫ (S.h₃τ₁.desc' p hp).val =
        ((S.h₀τ₃.lift' k hk).val ≫ S.δ) ≫ (S.h₃τ₁.desc' p hp).val :=
      (Category.assoc _ _ _).symm
    _ = (x₁ ≫ S.v₂₃.τ₁) ≫ (S.h₃τ₁.desc' p hp).val :=
      congrArg (fun f => f ≫ (S.h₃τ₁.desc' p hp).val) hδ
    _ = x₁ ≫ p := by
      rw [Category.assoc, (S.h₃τ₁.desc' p hp).property]

end CategoryTheory.ShortComplex.SnakeInput
