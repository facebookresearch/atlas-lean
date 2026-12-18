import MathlibExt.Algebra.Homology.ShortComplex.SnakeOriginalChartNaturality

/-!
# Naturality in original universal kernel and quotient coordinates

Let \(C\) be abelian. For every native snake input \(S\), retain an original kernel
fork \(K_S\) of its right vertical map and an original cokernel cofork \(Q_S\) of
its left vertical map, together with their actual universal properties. Uniqueness
of these limits and colimits earns the charts to the chosen native outer rows.

The original row maps are the native outer maps in these earned coordinates. Their
inclusion and projection characteristics recover the original middle squares; identity
and composition hold in the same category. The connecting map is natural for these
row maps by the native snake square. No chart isomorphism or connecting equality is
an input. Concrete module applications supply the universal properties from their
actual kernel subtype and quotient pairs.

Source: native uniqueness of limits and colimits, `SnakeInput.Hom` middle squares,
and `SnakeInput.naturality_δ`.
-/

noncomputable section

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (K : (S : SnakeInput C) → KernelFork S.v₁₂.τ₃)
  (hK : ∀ S, IsLimit (K S))
  (Q : (S : SnakeInput C) → CokernelCofork S.v₁₂.τ₁)
  (hQ : ∀ S, IsColimit (Q S))

/-- For the original universal kernel fork \(K_S\), native limit uniqueness earns
\(e_K:K_S.pt\cong S.L_0.X_3\), with no supplied chart isomorphism. -/
def originalUniversalKernelChart (S : SnakeInput C) : (K S).pt ≅ S.L₀.X₃ :=
  (hK S).conePointUniqueUpToIso S.h₀τ₃

/-- For the original universal cofork \(Q_S\), native colimit uniqueness earns
\(e_Q:S.L_3.X_1\cong Q_S.pt\). -/
def originalUniversalCokernelChart (S : SnakeInput C) : S.L₃.X₁ ≅ (Q S).pt :=
  S.h₃τ₁.coconePointUniqueUpToIso (hQ S)

/-- The earned kernel chart has the original inclusion characteristic
\(S.v_{01,3}\circ e_K=K_S.ι\). -/
theorem originalUniversalKernelChart_hom_comp (S : SnakeInput C) :
    (originalUniversalKernelChart K hK S).hom ≫ S.v₀₁.τ₃ = (K S).ι :=
  (hK S).conePointUniqueUpToIso_hom_comp S.h₀τ₃ WalkingParallelPair.zero

/-- The inverse kernel chart recovers the chosen native inclusion:
\(K_S.ι\circ e_K^{-1}=S.v_{01,3}\). -/
theorem originalUniversalKernelChart_inv_comp (S : SnakeInput C) :
    (originalUniversalKernelChart K hK S).inv ≫ (K S).ι = S.v₀₁.τ₃ :=
  (hK S).conePointUniqueUpToIso_inv_comp S.h₀τ₃ WalkingParallelPair.zero

/-- The earned quotient chart retains the original projection:
\(e_Q\circ S.v_{23,1}=Q_S.π\). -/
theorem originalUniversalCokernelChart_comp_hom (S : SnakeInput C) :
    S.v₂₃.τ₁ ≫ (originalUniversalCokernelChart Q hQ S).hom = (Q S).π :=
  S.h₃τ₁.comp_coconePointUniqueUpToIso_hom (hQ S) WalkingParallelPair.one

/-- The inverse quotient chart recovers the chosen native projection:
\(e_Q^{-1}\circ Q_S.π=S.v_{23,1}\). -/
theorem originalUniversalCokernelChart_comp_inv (S : SnakeInput C) :
    (Q S).π ≫ (originalUniversalCokernelChart Q hQ S).inv = S.v₂₃.τ₁ :=
  S.h₃τ₁.comp_coconePointUniqueUpToIso_inv (hQ S) WalkingParallelPair.one

/-- An actual snake map \(F:S\to T\) induces the original kernel-row map
\(e_{K,T}^{-1}\circ F_{0,3}\circ e_{K,S}\). -/
def originalUniversalKernelMap {S T : SnakeInput C} (F : S ⟶ T) : (K S).pt ⟶ (K T).pt :=
  (originalUniversalKernelChart K hK S).hom ≫ F.f₀.τ₃ ≫
    (originalUniversalKernelChart K hK T).inv

/-- The same snake map induces the original quotient-row map
\(e_{Q,T}\circ F_{3,1}\circ e_{Q,S}^{-1}\). -/
def originalUniversalCokernelMap {S T : SnakeInput C} (F : S ⟶ T) : (Q S).pt ⟶ (Q T).pt :=
  (originalUniversalCokernelChart Q hQ S).inv ≫ F.f₃.τ₁ ≫
    (originalUniversalCokernelChart Q hQ T).hom

/-- The original connecting morphism is the actual native map in the earned charts:
\(D_S=e_{Q,S}\circ\delta_S\circ e_{K,S}\). -/
def originalUniversalConnectingMap (S : SnakeInput C) : (K S).pt ⟶ (Q S).pt :=
  (originalUniversalKernelChart K hK S).hom ≫ S.δ ≫
    (originalUniversalCokernelChart Q hQ S).hom

/-- The original kernel-row map retains the actual middle inclusion square:
\(K_T.ι\circ K(F)=F_{1,3}\circ K_S.ι\). -/
theorem originalUniversalKernelMap_comp_ι {S T : SnakeInput C} (F : S ⟶ T) :
    originalUniversalKernelMap K hK F ≫ (K T).ι = (K S).ι ≫ F.f₁.τ₃ := by
  have hm := congrArg (fun f => f.τ₃) F.comm₀₁
  change F.f₀.τ₃ ≫ T.v₀₁.τ₃ = S.v₀₁.τ₃ ≫ F.f₁.τ₃ at hm
  dsimp only [originalUniversalKernelMap]
  simp only [Category.assoc, originalUniversalKernelChart_inv_comp]
  rw [hm, ← Category.assoc, originalUniversalKernelChart_hom_comp]

/-- The original quotient-row map retains the actual middle projection square:
\(Q(F)\circ Q_S.π=Q_T.π\circ F_{2,1}\). -/
theorem originalUniversalCokernelMap_π_comp {S T : SnakeInput C} (F : S ⟶ T) :
    (Q S).π ≫ originalUniversalCokernelMap Q hQ F = F.f₂.τ₁ ≫ (Q T).π := by
  have hm := congrArg (fun f => f.τ₁) F.comm₂₃
  change F.f₂.τ₁ ≫ T.v₂₃.τ₁ = S.v₂₃.τ₁ ≫ F.f₃.τ₁ at hm
  dsimp only [originalUniversalCokernelMap]
  rw [← Category.assoc, originalUniversalCokernelChart_comp_inv,
    ← Category.assoc, ← hm, Category.assoc, originalUniversalCokernelChart_comp_hom]

/-- Identity of a snake input induces identity on its original universal kernel row. -/
theorem originalUniversalKernelMap_id (S : SnakeInput C) :
    originalUniversalKernelMap K hK (𝟙 S) = 𝟙 (K S).pt := by
  simp [originalUniversalKernelMap]

/-- Identity of a snake input induces identity on its original universal quotient row. -/
theorem originalUniversalCokernelMap_id (S : SnakeInput C) :
    originalUniversalCokernelMap Q hQ (𝟙 S) = 𝟙 (Q S).pt := by
  simp [originalUniversalCokernelMap]

/-- Composable native snake maps compose their original kernel-row maps in the same category. -/
theorem originalUniversalKernelMap_comp {S T U : SnakeInput C} (F : S ⟶ T) (G : T ⟶ U) :
    originalUniversalKernelMap K hK (F ≫ G) =
      originalUniversalKernelMap K hK F ≫ originalUniversalKernelMap K hK G := by
  simp [originalUniversalKernelMap, Category.assoc]

/-- Composable native snake maps compose their original quotient-row maps in the same category. -/
theorem originalUniversalCokernelMap_comp {S T U : SnakeInput C} (F : S ⟶ T) (G : T ⟶ U) :
    originalUniversalCokernelMap Q hQ (F ≫ G) =
      originalUniversalCokernelMap Q hQ F ≫ originalUniversalCokernelMap Q hQ G := by
  simp [originalUniversalCokernelMap, Category.assoc]

/-- Actual native connecting naturality becomes
\(Q(F)\circ D_S=D_T\circ K(F)\) in the original universal coordinates. -/
theorem originalUniversalConnectingMap_naturality {S T : SnakeInput C} (F : S ⟶ T) :
    originalUniversalConnectingMap K hK Q hQ S ≫ originalUniversalCokernelMap Q hQ F =
      originalUniversalKernelMap K hK F ≫ originalUniversalConnectingMap K hK Q hQ T := by
  have h := congrArg (fun f => (originalUniversalKernelChart K hK S).hom ≫ f ≫
    (originalUniversalCokernelChart Q hQ T).hom) (naturality_δ F)
  simpa [originalUniversalConnectingMap, originalUniversalCokernelMap,
    originalUniversalKernelMap, Category.assoc] using h

end CategoryTheory.ShortComplex.SnakeInput
