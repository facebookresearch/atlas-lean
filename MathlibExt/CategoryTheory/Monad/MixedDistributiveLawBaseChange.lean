/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawMonadicity
public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange

/-!
# Base change of mixed distributive laws

Let `Λ` be a mixed distributive law of a monad `T` over a comonad `G` on `C`, and `Λ'` one of `S`
over `H` on `D`. A base change from `Λ` to `Λ'` along `F : C ⥤ D` is a monad comparison
`σ : F ⋙ S ⟶ T ⋙ F` and a comonad comparison `λ : G ⋙ F ⟶ F ⋙ H` with
`S(λ_A) ≫ Λ'_(F A) ≫ H(σ_A) = σ_(G A) ≫ F(Λ_A) ≫ λ_(T A)`. Base changes compose, and
compatible carrier transformations form their 2-cells.

A base change transports compatible algebra–coalgebra pairs in both presentations: `λ` lifts to
a comonad comparison between the lifted comonads on algebras, and `σ` to a monad comparison
between the lifted monads on coalgebras. Both transports send `((A, a), c)` to
`((F A, σ_A ≫ F a), F c ≫ λ_A)`, commute strictly with the identification of the two
presentations and with the projections, and are natural in compatible carrier transformations;
the two actions of such a transformation agree under that identification.

## References

* J. Power and H. Watanabe, *Combining a monad and a comonad*, Theoret. Comput. Sci. 280 (2002),
  137–162.
* R. Street, *The formal theory of monads*, J. Pure Appl. Algebra 2 (1972), 149–168.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.MixedDistributiveLaw

open Category

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {T : Monad C} {G : Comonad C} {S : Monad D} {H : Comonad D}
variable {U : Monad E} {K : Comonad E}

/-- A base change from a mixed distributive law `Λ` of `T` over `G` to one `Λ'` of `S` over `H`
along `F : C ⥤ D`: a monad comparison `σ : F ⋙ S ⟶ T ⋙ F` and a comonad comparison
`λ : G ⋙ F ⟶ F ⋙ H` such that `S(λ_A) ≫ Λ'_(F A) ≫ H(σ_A) = σ_(G A) ≫ F(Λ_A) ≫ λ_(T A)` for
every `A : C`. -/
structure BaseChange (Λ : MixedDistributiveLaw T G) (Λ' : MixedDistributiveLaw S H)
    (F : C ⥤ D) where
  /-- The monad comparison `σ : F ⋙ S ⟶ T ⋙ F`. -/
  monadBaseChange : Monad.EMBaseChange T S F
  /-- The comonad comparison `λ : G ⋙ F ⟶ F ⋙ H`. -/
  comonadBaseChange : Comonad.CoEMBaseChange G H F
  /-- The compatibility `S(λ_A) ≫ Λ'_(F A) ≫ H(σ_A) = σ_(G A) ≫ F(Λ_A) ≫ λ_(T A)`. -/
  law_app : ∀ A,
    S.map (comonadBaseChange.comparison.app A) ≫ Λ'.app (F.obj A) ≫
        H.map (monadBaseChange.comparison.app A) =
      monadBaseChange.comparison.app (G.obj A) ≫ F.map (Λ.app A) ≫
        comonadBaseChange.comparison.app (T.obj A)

/-- A mixed distributive law `Λ` of `T` over `G` is a monad comparison of `T` with itself along
`G`, with comparison `Λ : G ⋙ T ⟶ T ⋙ G`; its unit and multiplication equations are those of
`Λ`. -/
def toEMBaseChange (Λ : MixedDistributiveLaw T G) : Monad.EMBaseChange T T G.toFunctor where
  comparison := Λ.toNatTrans
  unit_app := Λ.app_η
  multiplication_app := Λ.app_μ

/-- A mixed distributive law `Λ` of `T` over `G` is a comonad comparison of `G` with itself along
`T`, with comparison `Λ : G ⋙ T ⟶ T ⋙ G`; its counit and comultiplication equations are those of
`Λ`. -/
def toCoEMBaseChange (Λ : MixedDistributiveLaw T G) :
    Comonad.CoEMBaseChange G G T.toFunctor where
  comparison := Λ.toNatTrans
  counit_app := Λ.app_ε
  comultiplication_app := Λ.app_δ

namespace BaseChange

variable {Λ : MixedDistributiveLaw T G} {Λ' : MixedDistributiveLaw S H}
variable {Λ'' : MixedDistributiveLaw U K}

/-- The identity base change of `Λ`, with carrier `𝟭 C` and identity comparisons. -/
def id (Λ : MixedDistributiveLaw T G) : BaseChange Λ Λ (𝟭 C) where
  monadBaseChange := Monad.EMBaseChange.id T
  comonadBaseChange := Comonad.CoEMBaseChange.id G
  law_app A := by
    change T.map (𝟙 (G.obj A)) ≫ Λ.app A ≫ G.map (𝟙 (T.obj A)) =
      𝟙 (T.obj (G.obj A)) ≫ Λ.app A ≫ 𝟙 (G.obj (T.obj A))
    simp

/-- The composite of base changes along `F` and `Q`, with carrier `F ⋙ Q`, monad comparison
`σ^N_(F X) ≫ Q(σ^M_X)` and comonad comparison `Q(λ^M_X) ≫ λ^N_(F X)`. -/
def comp {F : C ⥤ D} {Q : D ⥤ E} (M : BaseChange Λ Λ' F) (N : BaseChange Λ' Λ'' Q) :
    BaseChange Λ Λ'' (F ⋙ Q) where
  monadBaseChange := M.monadBaseChange.comp N.monadBaseChange
  comonadBaseChange := M.comonadBaseChange.comp N.comonadBaseChange
  law_app A := by
    change U.map (Q.map (M.comonadBaseChange.comparison.app A) ≫
          N.comonadBaseChange.comparison.app (F.obj A)) ≫ Λ''.app (Q.obj (F.obj A)) ≫
        K.map (N.monadBaseChange.comparison.app (F.obj A) ≫
          Q.map (M.monadBaseChange.comparison.app A)) =
      (N.monadBaseChange.comparison.app (F.obj (G.obj A)) ≫
          Q.map (M.monadBaseChange.comparison.app (G.obj A))) ≫
        Q.map (F.map (Λ.app A)) ≫
          (Q.map (M.comonadBaseChange.comparison.app (T.obj A)) ≫
            N.comonadBaseChange.comparison.app (F.obj (T.obj A)))
    have hσ : U.map (Q.map (M.comonadBaseChange.comparison.app A)) ≫
        N.monadBaseChange.comparison.app (H.obj (F.obj A)) =
      N.monadBaseChange.comparison.app (F.obj (G.obj A)) ≫
        Q.map (S.map (M.comonadBaseChange.comparison.app A)) :=
      N.monadBaseChange.comparison.naturality (M.comonadBaseChange.comparison.app A)
    have hlam : Q.map (H.map (M.monadBaseChange.comparison.app A)) ≫
        N.comonadBaseChange.comparison.app (F.obj (T.obj A)) =
      N.comonadBaseChange.comparison.app (S.obj (F.obj A)) ≫
        K.map (Q.map (M.monadBaseChange.comparison.app A)) :=
      N.comonadBaseChange.comparison.naturality (M.monadBaseChange.comparison.app A)
    have hM := congrArg Q.map (M.law_app A)
    simp only [Functor.map_comp] at hM
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% N.law_app (F.obj A), reassoc_of% hσ, ← hlam, reassoc_of% hM]

variable {F₁ F₂ F₃ : C ⥤ D}

/-- A carrier natural transformation `α : F₁ ⟶ F₂` compatible with both comparisons:
`S(α_A) ≫ σ^N_A = σ^M_A ≫ α_(T A)` and `λ^M_A ≫ H(α_A) = α_(G A) ≫ λ^N_A` for every `A`. -/
structure TwoCell (M : BaseChange Λ Λ' F₁) (N : BaseChange Λ Λ' F₂) where
  /-- The carrier natural transformation `F₁ ⟶ F₂`. -/
  carrier : F₁ ⟶ F₂
  /-- The square `S(α_A) ≫ σ^N_A = σ^M_A ≫ α_(T A)`. -/
  monad_app : ∀ A,
    S.map (carrier.app A) ≫ N.monadBaseChange.comparison.app A =
      M.monadBaseChange.comparison.app A ≫ carrier.app (T.obj A)
  /-- The square `λ^M_A ≫ H(α_A) = α_(G A) ≫ λ^N_A`. -/
  comonad_app : ∀ A,
    M.comonadBaseChange.comparison.app A ≫ H.map (carrier.app A) =
      carrier.app (G.obj A) ≫ N.comonadBaseChange.comparison.app A

namespace TwoCell

variable {M : BaseChange Λ Λ' F₁} {N : BaseChange Λ Λ' F₂} {P : BaseChange Λ Λ' F₃}

/-- Compatible transformations are determined by their carrier natural transformations. -/
@[ext]
theorem ext {α β : TwoCell M N} (h : α.carrier = β.carrier) : α = β := by
  cases α
  cases β
  cases h
  rfl

/-- The underlying 2-cell of monad comparisons. -/
def toEM (α : TwoCell M N) : Monad.EMBaseChange.TwoCell M.monadBaseChange N.monadBaseChange where
  carrier := α.carrier
  compatibility_app := α.monad_app

/-- The underlying 2-cell of comonad comparisons. -/
def toCoEM (α : TwoCell M N) :
    Comonad.CoEMBaseChange.TwoCell M.comonadBaseChange N.comonadBaseChange where
  carrier := α.carrier
  compatibility_app := α.comonad_app

/-- The identity compatible transformation, with carrier `𝟙 F₁`. -/
def id (M : BaseChange Λ Λ' F₁) : TwoCell M M where
  carrier := 𝟙 F₁
  monad_app := (Monad.EMBaseChange.TwoCell.id M.monadBaseChange).compatibility_app
  comonad_app := (Comonad.CoEMBaseChange.TwoCell.id M.comonadBaseChange).compatibility_app

/-- Vertical composition, with carrier `α.carrier ≫ β.carrier`. -/
def comp (α : TwoCell M N) (β : TwoCell N P) : TwoCell M P where
  carrier := α.carrier ≫ β.carrier
  monad_app := (α.toEM.comp β.toEM).compatibility_app
  comonad_app := (α.toCoEM.comp β.toCoEM).compatibility_app

end TwoCell

variable (M : BaseChange Λ Λ' F₁)

/-- The comonad comparison between the lifted comonads `Λ.liftComonadToAlgebra` and
`Λ'.liftComonadToAlgebra` along algebra transport `M.monadBaseChange.lift`; its component at an
algebra `(A, a)` has underlying map `λ_A : F (G A) ⟶ H (F A)`. -/
def algebraCoBaseChange :
    Comonad.CoEMBaseChange Λ.liftComonadToAlgebra Λ'.liftComonadToAlgebra
      M.monadBaseChange.lift where
  comparison :=
    { app A :=
        { f := M.comonadBaseChange.comparison.app A.A
          h := by
            change S.map (M.comonadBaseChange.comparison.app A.A) ≫
                (Λ'.app (F₁.obj A.A) ≫
                  H.map (M.monadBaseChange.comparison.app A.A ≫ F₁.map A.a)) =
              (M.monadBaseChange.comparison.app (G.obj A.A) ≫
                F₁.map (Λ.app A.A ≫ G.map A.a)) ≫ M.comonadBaseChange.comparison.app A.A
            have hnat : M.comonadBaseChange.comparison.app (T.obj A.A) ≫ H.map (F₁.map A.a) =
                F₁.map (G.map A.a) ≫ M.comonadBaseChange.comparison.app A.A :=
              (M.comonadBaseChange.comparison.naturality A.a).symm
            rw [H.map_comp, F₁.map_comp]
            simp only [Category.assoc]
            rw [reassoc_of% M.law_app A.A, hnat] }
      naturality _ _ f := by
        apply Monad.Algebra.Hom.ext
        exact M.comonadBaseChange.comparison.naturality f.f }
  counit_app A := by
    apply Monad.Algebra.Hom.ext
    exact M.comonadBaseChange.counit_app A.A
  comultiplication_app A := by
    apply Monad.Algebra.Hom.ext
    exact M.comonadBaseChange.comultiplication_app A.A

/-- The monad comparison between the lifted monads `Λ.liftMonadToCoalgebra` and
`Λ'.liftMonadToCoalgebra` along coalgebra transport `M.comonadBaseChange.lift`; its component at
a coalgebra `(A, c)` has underlying map `σ_A : S (F A) ⟶ F (T A)`. -/
def coalgebraMonadBaseChange :
    Monad.EMBaseChange Λ.liftMonadToCoalgebra Λ'.liftMonadToCoalgebra
      M.comonadBaseChange.lift where
  comparison :=
    { app A :=
        { f := M.monadBaseChange.comparison.app A.A
          h := by
            change (S.map (F₁.map A.a ≫ M.comonadBaseChange.comparison.app A.A) ≫
                Λ'.app (F₁.obj A.A)) ≫ H.map (M.monadBaseChange.comparison.app A.A) =
              M.monadBaseChange.comparison.app A.A ≫
                (F₁.map (T.map A.a ≫ Λ.app A.A) ≫
                  M.comonadBaseChange.comparison.app (T.obj A.A))
            have hnat : S.map (F₁.map A.a) ≫ M.monadBaseChange.comparison.app (G.obj A.A) =
                M.monadBaseChange.comparison.app A.A ≫ F₁.map (T.map A.a) :=
              M.monadBaseChange.comparison.naturality A.a
            rw [S.map_comp, F₁.map_comp]
            simp only [Category.assoc]
            rw [M.law_app A.A, reassoc_of% hnat] }
      naturality _ _ f := by
        apply Comonad.Coalgebra.Hom.ext
        exact M.monadBaseChange.comparison.naturality f.f }
  unit_app A := by
    apply Comonad.Coalgebra.Hom.ext
    exact M.monadBaseChange.unit_app A.A
  multiplication_app A := by
    apply Comonad.Coalgebra.Hom.ext
    exact M.monadBaseChange.multiplication_app A.A

/-- Transport of coalgebras of the lifted comonad, sending `((A, a), c)` to
`((F A, σ_A ≫ F a), F c ≫ λ_A)` and acting by `F` on underlying maps. -/
def bialgebraLift : Λ.liftComonadToAlgebra.Coalgebra ⥤ Λ'.liftComonadToAlgebra.Coalgebra :=
  M.algebraCoBaseChange.lift

/-- Transport of algebras of the lifted monad, sending `((A, c), a)` to
`((F A, F c ≫ λ_A), σ_A ≫ F a)` and acting by `F` on underlying maps. -/
def cobialgebraLift : Λ.liftMonadToCoalgebra.Algebra ⥤ Λ'.liftMonadToCoalgebra.Algebra :=
  M.coalgebraMonadBaseChange.lift

/-- The transported action of `((A, a), c)` is `σ_A ≫ F a`. -/
@[simp]
theorem bialgebraLift_obj_A_a (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (M.bialgebraLift.obj A).A.a = M.monadBaseChange.comparison.app A.A.A ≫ F₁.map A.A.a := rfl

/-- The transported coaction of `((A, a), c)` is `F c ≫ λ_A`. -/
@[simp]
theorem bialgebraLift_obj_a_f (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (M.bialgebraLift.obj A).a.f =
      F₁.map A.a.f ≫ M.comonadBaseChange.comparison.app A.A.A := rfl

/-- Transport of compatible pairs acts by `F` on underlying maps. -/
@[simp]
theorem bialgebraLift_map_f_f {A B : Λ.liftComonadToAlgebra.Coalgebra} (f : A ⟶ B) :
    (M.bialgebraLift.map f).f.f = F₁.map f.f.f := rfl

/-- The two transports agree under the identification of the two presentations of compatible
pairs. -/
theorem bialgebraLift_comp_coalgebraToAlgebra :
    M.bialgebraLift ⋙ Λ'.coalgebraToAlgebra = Λ.coalgebraToAlgebra ⋙ M.cobialgebraLift := rfl

/-- The inverse identifications of the two presentations also commute with transport. -/
theorem cobialgebraLift_comp_algebraToCoalgebra :
    M.cobialgebraLift ⋙ Λ'.algebraToCoalgebra = Λ.algebraToCoalgebra ⋙ M.bialgebraLift := rfl

/-- Transport of compatible pairs commutes with keeping the coalgebra. -/
theorem bialgebraLift_comp_bialgebraToCoalgebra :
    M.bialgebraLift ⋙ Λ'.bialgebraToCoalgebra =
      Λ.bialgebraToCoalgebra ⋙ M.comonadBaseChange.lift := rfl

/-- Transport of compatible pairs commutes with keeping the algebra. -/
theorem bialgebraLift_comp_forget :
    M.bialgebraLift ⋙ Λ'.liftComonadToAlgebra.forget =
      Λ.liftComonadToAlgebra.forget ⋙ M.monadBaseChange.lift := rfl

/-- The transported coaction of `((A, c), a)` is `F c ≫ λ_A`. -/
@[simp]
theorem cobialgebraLift_obj_A_a (A : Λ.liftMonadToCoalgebra.Algebra) :
    (M.cobialgebraLift.obj A).A.a = F₁.map A.A.a ≫ M.comonadBaseChange.comparison.app A.A.A :=
  rfl

/-- The transported action of `((A, c), a)` is `σ_A ≫ F a`. -/
@[simp]
theorem cobialgebraLift_obj_a_f (A : Λ.liftMonadToCoalgebra.Algebra) :
    (M.cobialgebraLift.obj A).a.f = M.monadBaseChange.comparison.app A.A.A ≫ F₁.map A.a.f :=
  rfl

/-- Transport of algebras of the lifted monad acts by `F` on underlying maps. -/
@[simp]
theorem cobialgebraLift_map_f_f {A B : Λ.liftMonadToCoalgebra.Algebra} (f : A ⟶ B) :
    (M.cobialgebraLift.map f).f.f = F₁.map f.f.f := rfl

/-- Transport of algebras of the lifted monad commutes with keeping the algebra. -/
theorem cobialgebraLift_comp_cobialgebraToAlgebra :
    M.cobialgebraLift ⋙ Λ'.cobialgebraToAlgebra =
      Λ.cobialgebraToAlgebra ⋙ M.monadBaseChange.lift := rfl

/-- Transport of algebras of the lifted monad commutes with keeping the coalgebra. -/
theorem cobialgebraLift_comp_forget :
    M.cobialgebraLift ⋙ Λ'.liftMonadToCoalgebra.forget =
      Λ.liftMonadToCoalgebra.forget ⋙ M.comonadBaseChange.lift := rfl

variable {M} {N : BaseChange Λ Λ' F₂}

/-- A compatible carrier transformation lifts to the comonad comparisons of the lifted comonads,
with carrier the lifted transformation of algebra transports. -/
def TwoCell.algebraCoBaseChange (α : TwoCell M N) :
    Comonad.CoEMBaseChange.TwoCell M.algebraCoBaseChange N.algebraCoBaseChange where
  carrier := α.toEM.lift
  compatibility_app A := by
    apply Monad.Algebra.Hom.ext
    exact α.comonad_app A.A

/-- A compatible carrier transformation acts on transported compatible pairs with component
`α_A` at `((A, a), c)`. -/
def TwoCell.bialgebraLift (α : TwoCell M N) : M.bialgebraLift ⟶ N.bialgebraLift :=
  α.algebraCoBaseChange.lift

/-- The component of the induced transformation of compatible pairs is `α_A`. -/
@[simp]
theorem TwoCell.bialgebraLift_app_f_f (α : TwoCell M N) (A : Λ.liftComonadToAlgebra.Coalgebra) :
    ((α.bialgebraLift).app A).f.f = α.carrier.app A.A.A := rfl

/-- A compatible carrier transformation lifts to the monad comparisons of the lifted monads, with
carrier the lifted transformation of coalgebra transports. -/
def TwoCell.coalgebraMonadBaseChange (α : TwoCell M N) :
    Monad.EMBaseChange.TwoCell M.coalgebraMonadBaseChange N.coalgebraMonadBaseChange where
  carrier := α.toCoEM.lift
  compatibility_app A := by
    apply Comonad.Coalgebra.Hom.ext
    exact α.monad_app A.A

/-- A compatible carrier transformation acts on transported algebras of the lifted monad with
component `α_A` at `((A, c), a)`. -/
def TwoCell.cobialgebraLift (α : TwoCell M N) : M.cobialgebraLift ⟶ N.cobialgebraLift :=
  α.coalgebraMonadBaseChange.lift

/-- The component of the induced transformation of algebras of the lifted monad is `α_A`. -/
@[simp]
theorem TwoCell.cobialgebraLift_app_f_f (α : TwoCell M N) (A : Λ.liftMonadToCoalgebra.Algebra) :
    ((α.cobialgebraLift).app A).f.f = α.carrier.app A.A.A := rfl

/-- The two actions of a compatible carrier transformation agree under the identification of the
two presentations: `α.bialgebraLift` whiskered by `Λ'.coalgebraToAlgebra` is
`α.cobialgebraLift` whiskered by `Λ.coalgebraToAlgebra`. -/
theorem TwoCell.whiskerRight_bialgebraLift (α : TwoCell M N) :
    Functor.whiskerRight α.bialgebraLift Λ'.coalgebraToAlgebra =
      Functor.whiskerLeft Λ.coalgebraToAlgebra α.cobialgebraLift := rfl

end BaseChange

end CategoryTheory.MixedDistributiveLaw
