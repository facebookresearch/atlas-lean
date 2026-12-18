import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Native connecting naturality in original universal point diagrams

Let \(J\) be an arbitrary category and \(F:J\to\operatorname{SnakeInput}(C)\)
an actual native snake diagram in an abelian category. At each object retain an
original kernel fork \(K_X\) and quotient cofork \(Q_X\), with their actual universal
properties. Their maps are obtained from the original middle squares through native
kernel and cokernel universality, rather than supplied chart isomorphisms.

These original points form functors. Native connecting values in the earned original
coordinates form a natural transformation between them. Identity and composition
are the functor laws, earned through actual inclusion/projection cancellation.

Source: native `KernelFork.mapOfIsLimit`, `CokernelCofork.mapOfIsColimit`, uniqueness
of their universal cones and `SnakeInput.naturality_δ`.
-/

noncomputable section

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

universe uJ vJ uC vC

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (F : J ⥤ SnakeInput C)
  (K : (X : J) → KernelFork (F.obj X).v₁₂.τ₃) (hK : ∀ X, IsLimit (K X))
  (Q : (X : J) → CokernelCofork (F.obj X).v₁₂.τ₁) (hQ : ∀ X, IsColimit (Q X))

/-- Original universal kernel points of an actual native snake diagram form a
functor \(X\mapsto K_X.pt\); each map is the actual native lift of the middle
kernel square. Source: native kernel maps and original inclusion cancellation. -/
def originalKernelPointFunctor : J ⥤ C where
  obj X := (K X).pt
  map {X Y} f := KernelFork.mapOfIsLimit (K X) (hK Y)
    (Arrow.homMk (F.map f).f₁.τ₃ (F.map f).f₂.τ₃
      (by exact (congrArg (fun g => g.τ₃) (F.map f).comm₁₂).symm))
  map_id X := by
    letI := mono_of_isLimit_fork (hK X)
    apply (cancel_mono (K X).ι).1
    simp [KernelFork.mapOfIsLimit_ι]
  map_comp {X Y Z} f g := by
    letI := mono_of_isLimit_fork (hK Z)
    apply (cancel_mono (K Z).ι).1
    simp [KernelFork.mapOfIsLimit_ι, KernelFork.mapOfIsLimit_ι_assoc, Category.assoc]

/-- Original universal quotient points of the same native snake diagram form a
functor \(X\mapsto Q_X.pt\); each map is the actual descent of its middle quotient
square. Source: native cokernel maps and original projection cancellation. -/
def originalCokernelPointFunctor : J ⥤ C where
  obj X := (Q X).pt
  map {X Y} f := CokernelCofork.mapOfIsColimit (hQ X) (Q Y)
    (Arrow.homMk (F.map f).f₁.τ₁ (F.map f).f₂.τ₁
      (by exact (congrArg (fun g => g.τ₁) (F.map f).comm₁₂).symm))
  map_id X := by
    letI := epi_of_isColimit_cofork (hQ X)
    apply (cancel_epi (Q X).π).1
    simp [CokernelCofork.π_mapOfIsColimit]
  map_comp {X Y Z} f g := by
    letI := epi_of_isColimit_cofork (hQ X)
    apply (cancel_epi (Q X).π).1
    simp [CokernelCofork.π_mapOfIsColimit,
      CokernelCofork.π_mapOfIsColimit_assoc, Category.assoc]

/-- The original kernel functor map retains its middle inclusion square:
\(K_Y.ι\circ K(f)=F(f)_{1,3}\circ K_X.ι\).
Source: the native kernel lift characteristic. -/
theorem originalKernelPointFunctor_map_ι {X Y : J} (f : X ⟶ Y) :
    (originalKernelPointFunctor F K hK).map f ≫ (K Y).ι =
      (K X).ι ≫ (F.map f).f₁.τ₃ := by
  apply KernelFork.mapOfIsLimit_ι

/-- The original quotient functor map retains its middle projection square:
\(Q(f)\circ Q_X.π=Q_Y.π\circ F(f)_{2,1}\).
Source: the native cokernel descent characteristic. -/
theorem originalCokernelPointFunctor_π_map {X Y : J} (f : X ⟶ Y) :
    (Q X).π ≫ (originalCokernelPointFunctor F Q hQ).map f =
      (F.map f).f₂.τ₁ ≫ (Q Y).π := by
  apply CokernelCofork.π_mapOfIsColimit

/-- The original kernel point map commutes with the two earned chosen-kernel
identifications. Source: original inclusion characteristics, the native outer-row
square and cancellation against the chosen kernel inclusion. -/
theorem originalKernelPointFunctor_map_chosen {X Y : J} (f : X ⟶ Y) :
    (originalKernelPointFunctor F K hK).map f ≫
        ((hK Y).conePointUniqueUpToIso (F.obj Y).h₀τ₃).hom =
      ((hK X).conePointUniqueUpToIso (F.obj X).h₀τ₃).hom ≫ (F.map f).f₀.τ₃ := by
  let eX := (hK X).conePointUniqueUpToIso (F.obj X).h₀τ₃
  let eY := (hK Y).conePointUniqueUpToIso (F.obj Y).h₀τ₃
  have hx : eX.hom ≫ (F.obj X).v₀₁.τ₃ = (K X).ι :=
    (hK X).conePointUniqueUpToIso_hom_comp (F.obj X).h₀τ₃ WalkingParallelPair.zero
  have hy : eY.hom ≫ (F.obj Y).v₀₁.τ₃ = (K Y).ι :=
    (hK Y).conePointUniqueUpToIso_hom_comp (F.obj Y).h₀τ₃ WalkingParallelPair.zero
  have hm := congrArg (fun g => g.τ₃) (F.map f).comm₀₁
  change (F.map f).f₀.τ₃ ≫ (F.obj Y).v₀₁.τ₃ =
    (F.obj X).v₀₁.τ₃ ≫ (F.map f).f₁.τ₃ at hm
  apply (cancel_mono (F.obj Y).v₀₁.τ₃).1
  calc
    ((originalKernelPointFunctor F K hK).map f ≫ eY.hom) ≫ (F.obj Y).v₀₁.τ₃ =
        (K X).ι ≫ (F.map f).f₁.τ₃ := by
      rw [Category.assoc, hy, originalKernelPointFunctor_map_ι]
    _ = (eX.hom ≫ (F.map f).f₀.τ₃) ≫ (F.obj Y).v₀₁.τ₃ := by
      rw [Category.assoc, hm, ← Category.assoc, hx]

/-- The original quotient point map commutes with the two earned chosen-cokernel
identifications. Source: original projection characteristics, the native outer-row
square and cancellation against the chosen cokernel projection. -/
theorem originalCokernelPointFunctor_chosen_map {X Y : J} (f : X ⟶ Y) :
    ((F.obj X).h₃τ₁.coconePointUniqueUpToIso (hQ X)).hom ≫
        (originalCokernelPointFunctor F Q hQ).map f =
      (F.map f).f₃.τ₁ ≫ ((F.obj Y).h₃τ₁.coconePointUniqueUpToIso (hQ Y)).hom := by
  let eX := (F.obj X).h₃τ₁.coconePointUniqueUpToIso (hQ X)
  let eY := (F.obj Y).h₃τ₁.coconePointUniqueUpToIso (hQ Y)
  have hx : (F.obj X).v₂₃.τ₁ ≫ eX.hom = (Q X).π :=
    (F.obj X).h₃τ₁.comp_coconePointUniqueUpToIso_hom (hQ X) WalkingParallelPair.one
  have hy : (F.obj Y).v₂₃.τ₁ ≫ eY.hom = (Q Y).π :=
    (F.obj Y).h₃τ₁.comp_coconePointUniqueUpToIso_hom (hQ Y) WalkingParallelPair.one
  have hm := congrArg (fun g => g.τ₁) (F.map f).comm₂₃
  change (F.map f).f₂.τ₁ ≫ (F.obj Y).v₂₃.τ₁ =
    (F.obj X).v₂₃.τ₁ ≫ (F.map f).f₃.τ₁ at hm
  apply (cancel_epi (F.obj X).v₂₃.τ₁).1
  calc
    (F.obj X).v₂₃.τ₁ ≫ (eX.hom ≫ (originalCokernelPointFunctor F Q hQ).map f) =
        (F.map f).f₂.τ₁ ≫ (Q Y).π := by
      rw [← Category.assoc, hx, originalCokernelPointFunctor_π_map]
    _ = (F.obj X).v₂₃.τ₁ ≫ ((F.map f).f₃.τ₁ ≫ eY.hom) := by
      rw [← hy, ← Category.assoc, hm, Category.assoc]

/-- Original universal connecting values form a natural transformation between
the actual original point functors. Source: the two earned chosen-row squares
and native connecting naturality; no connecting equality or chart isomorphism is assumed. -/
def originalConnectingPointNatTrans :
    originalKernelPointFunctor F K hK ⟶ originalCokernelPointFunctor F Q hQ where
  app X := ((hK X).conePointUniqueUpToIso (F.obj X).h₀τ₃).hom ≫ (F.obj X).δ ≫
    ((F.obj X).h₃τ₁.coconePointUniqueUpToIso (hQ X)).hom
  naturality {X Y} f := by
    let eKX := (hK X).conePointUniqueUpToIso (F.obj X).h₀τ₃
    let eKY := (hK Y).conePointUniqueUpToIso (F.obj Y).h₀τ₃
    let eQX := (F.obj X).h₃τ₁.coconePointUniqueUpToIso (hQ X)
    let eQY := (F.obj Y).h₃τ₁.coconePointUniqueUpToIso (hQ Y)
    have hk := originalKernelPointFunctor_map_chosen F K hK f
    have hq := originalCokernelPointFunctor_chosen_map F Q hQ f
    have hδ := congrArg (fun g => eKX.hom ≫ g ≫ eQY.hom) (naturality_δ (F.map f))
    calc
      (originalKernelPointFunctor F K hK).map f ≫ eKY.hom ≫ (F.obj Y).δ ≫ eQY.hom =
          (eKX.hom ≫ (F.map f).f₀.τ₃) ≫ (F.obj Y).δ ≫ eQY.hom := by
        simpa only [Category.assoc] using
          congrArg (fun g => g ≫ (F.obj Y).δ ≫ eQY.hom) hk
      _ = eKX.hom ≫ (F.obj X).δ ≫ (F.map f).f₃.τ₁ ≫ eQY.hom := by
        simpa only [Category.assoc] using hδ.symm
      _ = (eKX.hom ≫ (F.obj X).δ ≫ eQX.hom) ≫
          (originalCokernelPointFunctor F Q hQ).map f := by
        simpa only [Category.assoc] using
          congrArg (fun g => eKX.hom ≫ (F.obj X).δ ≫ g) hq.symm

end CategoryTheory.ShortComplex.SnakeInput
