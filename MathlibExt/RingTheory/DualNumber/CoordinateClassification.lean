/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Derivation.Along

/-!
# Coordinate classification of dual-valued algebra maps

For commutative semiring `R`-algebras `B`, `A` and a family `c : ι → B`, the coordinates
of an algebra map `φ : B →ₐ[R] A` are `i ↦ φ (c i)`, and those of a derivation
`d` along `φ` are `i ↦ d (c i)`. If both coordinate maps are bijective, maps
`B →ₐ[R] A[ε]` are equivalent to pairs of maps `B →ₐ[R] A`: the first map is
reduction, and the second has coordinates `i ↦ (F (c i)).snd`.

Given bijective algebra-map coordinates into `A`, bijectivity of algebra-map
coordinates into `A[ε]` is equivalent to bijectivity of derivation coordinates
along every `φ : B →ₐ[R] A`. When `A` is a commutative ring, coordinate
uniqueness of derivations passes from `A` to `A[ε]`. No finite index,
smoothness, field, site or geometric hypothesis is used, and each statement
assumes only the coordinate properties it uses.
-/

@[expose] public section
noncomputable section

universe uR uB uA uC uι

variable {R : Type uR} {B : Type uB} {A : Type uA}
  [CommSemiring R] [CommSemiring B] [CommSemiring A] [Algebra R B] [Algebra R A]
  {ι : Type uι} (c : ι → B)

namespace AlgHom

variable (R A) in
/-- For a family `c : ι → B`, the coordinates `i ↦ φ (c i)` of an
`R`-algebra map `φ : B →ₐ[R] A`. No finiteness assumption on `ι` is made. -/
def coordinates (φ : B →ₐ[R] A) : ι → A := fun i ↦ φ (c i)

/-- The coordinates of `φ` at `i` are `φ (c i)`. -/
@[simp]
lemma coordinates_apply (φ : B →ₐ[R] A) (i : ι) : coordinates R A c φ i = φ (c i) := rfl

/-- For an `R`-algebra equivalence `e : A ≃ₐ[R] C`, bijectivity of algebra-map
coordinates on `c` into `A` implies it into `C`; all universes are independent. -/
lemma coordinates_bijective_of_algEquiv {C : Type uC} [CommSemiring C] [Algebra R C]
    (e : A ≃ₐ[R] C) (h : Function.Bijective (coordinates R A c)) :
    Function.Bijective (coordinates R C c) := by
  constructor
  · intro φ ψ hφψ
    have hcomp : e.symm.toAlgHom.comp φ = e.symm.toAlgHom.comp ψ :=
      h.1 (funext fun i ↦ congrArg e.symm (congrFun hφψ i))
    ext b
    exact e.symm.injective (DFunLike.congr_fun hcomp b)
  · intro v
    obtain ⟨φ, hφ⟩ := h.2 fun i ↦ e.symm (v i)
    refine ⟨e.toAlgHom.comp φ, funext fun i ↦ ?_⟩
    change e (φ (c i)) = v i
    rw [show φ (c i) = e.symm (v i) from congrFun hφ i, e.apply_symm_apply]

end AlgHom

namespace Derivation.Along

/-- For a family `c : ι → B` and `φ : B →ₐ[R] A`, the coordinates `i ↦ d (c i)`
of a derivation `d` along `φ` (target action restricted along `φ`). -/
def coordinates (φ : B →ₐ[R] A) (d : Along φ) : ι → A := fun i ↦ d (c i)

/-- The coordinates of a derivation `d` along `φ` at `i` are `d (c i)`. -/
@[simp]
lemma coordinates_apply (φ : B →ₐ[R] A) (d : Along φ) (i : ι) :
    coordinates c φ d i = d (c i) := rfl

/-- For an `R`-algebra equivalence `e : A ≃ₐ[R] C` and a fixed map `φ : B →ₐ[R] C`,
if derivation coordinates on `c` are bijective along `e.symm.comp φ`, they are
bijective along `φ`. No coordinate hypothesis on other base maps is required. -/
lemma coordinates_bijective_of_algEquiv {C : Type uC} [CommSemiring C] [Algebra R C]
    (e : A ≃ₐ[R] C) (φ : B →ₐ[R] C)
    (h : Function.Bijective (coordinates c (e.symm.toAlgHom.comp φ))) :
    Function.Bijective (coordinates c φ) := by
  have hround : φ = e.toAlgHom.comp (e.symm.toAlgHom.comp φ) := by
    ext b
    simp
  constructor
  · intro d d' hd
    have h' : map e.symm.toAlgHom d = map e.symm.toAlgHom d' :=
      h.1 (funext fun i ↦ congrArg e.symm (congrFun hd i))
    apply ext
    intro b
    have hb : e.symm (d b) = e.symm (d' b) := by
      let := (e.symm.toAlgHom.comp φ).toRingHom.toModule
      exact Derivation.congr_fun h' b
    exact e.symm.injective hb
  · intro v
    obtain ⟨d, hd⟩ := h.2 fun i ↦ e.symm (v i)
    refine ⟨rebase hround (map e.toAlgHom d), funext fun i ↦ ?_⟩
    rw [coordinates_apply, rebase_apply, map_apply]
    rw [show d (c i) = e.symm (v i) from congrFun hd i]
    exact e.apply_symm_apply (v i)

/-- Injectivity of algebra-map coordinates into `A[ε]` implies injectivity of
derivation coordinates along every fixed `φ : B →ₐ[R] A`; no surjectivity or
coordinate hypothesis on `A` is used. -/
lemma coordinates_injective_of_dual
    (hdual : Function.Injective (AlgHom.coordinates R (DualNumber A) c)) (φ : B →ₐ[R] A) :
    Function.Injective (coordinates c φ) := by
  intro d e h
  have hF : DualNumber.liftDerivation φ d = DualNumber.liftDerivation φ e :=
    hdual (funext fun i ↦ TrivSqZeroExt.ext rfl (congrFun h i))
  ext b
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hF b)

/-- If algebra-map coordinates into `A` are injective and those into `A[ε]` are
surjective, derivation coordinates along every `φ : B →ₐ[R] A` are surjective.
The derivation with tangent tuple `t` is the tangent coefficient of a dual map
with coordinates `i ↦ (φ (c i), t i)`, rebased along its reduction `φ`. -/
lemma coordinates_surjective_of_dual
    (hinj : Function.Injective (AlgHom.coordinates R A c))
    (hdual : Function.Surjective (AlgHom.coordinates R (DualNumber A) c)) (φ : B →ₐ[R] A) :
    Function.Surjective (coordinates c φ) := by
  intro t
  obtain ⟨F, hF⟩ := hdual fun i ↦ (φ (c i), t i)
  have hbase : φ = DualNumber.baseAlgHom F :=
    hinj (funext fun i ↦ (congrArg TrivSqZeroExt.fst (congrFun hF i)).symm)
  exact ⟨rebase hbase (DualNumber.tangentDerivation F), funext fun i ↦ by
    rw [coordinates_apply, rebase_apply]
    exact congrArg TrivSqZeroExt.snd (congrFun hF i)⟩

end Derivation.Along

namespace DualNumber

open Derivation.Along (coordinates)

/-- Given bijective derivation coordinates on `c` along every `φ : B →ₐ[R] A`, the
equivalence `(B →ₐ[R] A[ε]) ≃ (B →ₐ[R] A) × (ι → A)` sending `F` to
`(baseAlgHom F, i ↦ (F (c i)).snd)`. No hypothesis on algebra-map coordinates is used. -/
def coordinateTangentEquiv
    (hder : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ)) :
    (B →ₐ[R] DualNumber A) ≃ (B →ₐ[R] A) × (ι → A) :=
  (algHomEquivDerivation R B A).trans
    (Equiv.sigmaEquivProdOfEquiv fun φ ↦ Equiv.ofBijective _ (hder φ))

/-- The tangent tuple of `coordinateTangentEquiv` is `i ↦ (F (c i)).snd`. -/
@[simp]
lemma coordinateTangentEquiv_apply
    (hder : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ))
    (F : B →ₐ[R] DualNumber A) :
    coordinateTangentEquiv c hder F = (baseAlgHom F, fun i ↦ (F (c i)).snd) := rfl

/-- With bijective algebra-map coordinates into `A` and bijective derivation
coordinates along every `φ : B →ₐ[R] A`, the equivalence
`(B →ₐ[R] A[ε]) ≃ (B →ₐ[R] A) × (B →ₐ[R] A)`. Its first map is reduction; its
second is the algebra map whose coordinates are the tangent coordinates. -/
def coordinatePairEquiv (hfun : Function.Bijective (AlgHom.coordinates R A c))
    (hder : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ)) :
    (B →ₐ[R] DualNumber A) ≃ (B →ₐ[R] A) × (B →ₐ[R] A) :=
  (coordinateTangentEquiv c hder).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ hfun).symm)

variable {c}

/-- The first map of `coordinatePairEquiv` is the reduction `baseAlgHom F`. -/
@[simp]
lemma coordinatePairEquiv_fst (hfun : Function.Bijective (AlgHom.coordinates R A c))
    (hder : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ))
    (F : B →ₐ[R] DualNumber A) :
    (coordinatePairEquiv c hfun hder F).1 = baseAlgHom F := rfl

/-- The second map of `coordinatePairEquiv` sends `c i` to `(F (c i)).snd`. -/
@[simp]
lemma coordinatePairEquiv_snd_apply (hfun : Function.Bijective (AlgHom.coordinates R A c))
    (hder : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ))
    (F : B →ₐ[R] DualNumber A) (i : ι) :
    (coordinatePairEquiv c hfun hder F).2 (c i) = (F (c i)).snd :=
  congrFun ((Equiv.ofBijective _ hfun).apply_symm_apply fun i ↦ (F (c i)).snd) i

/-- The inverse of `coordinatePairEquiv` sends `(φ, ψ)` to a map with
`c i ↦ (φ (c i), ψ (c i))`. -/
@[simp]
lemma coordinatePairEquiv_symm_apply (hfun : Function.Bijective (AlgHom.coordinates R A c))
    (hder : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ))
    (φ ψ : B →ₐ[R] A) (i : ι) :
    (coordinatePairEquiv c hfun hder).symm (φ, ψ) (c i) = (φ (c i), ψ (c i)) :=
  TrivSqZeroExt.ext rfl
    (congrFun ((Equiv.ofBijective _ (hder φ)).apply_symm_apply
      (AlgHom.coordinates R A c ψ)) i)

/-- If both coordinate bijections hold in `A` and in `C`, classification commutes
with every algebra map `g : A →ₐ[R] C`, which need not be injective or surjective. -/
lemma coordinatePairEquiv_natural {C : Type uC} [CommSemiring C] [Algebra R C]
    (hfunA : Function.Bijective (AlgHom.coordinates R A c))
    (hderA : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ))
    (hfunC : Function.Bijective (AlgHom.coordinates R C c))
    (hderC : ∀ φ : B →ₐ[R] C, Function.Bijective (coordinates c φ))
    (g : A →ₐ[R] C) (F : B →ₐ[R] DualNumber A) :
    coordinatePairEquiv c hfunC hderC ((mapAlgHom g).comp F) =
      (g.comp (coordinatePairEquiv c hfunA hderA F).1,
        g.comp (coordinatePairEquiv c hfunA hderA F).2) := by
  refine Prod.ext (AlgHom.ext fun b ↦ fst_mapAlgHom g (F b)) (hfunC.1 (funext fun i ↦ ?_))
  change (coordinatePairEquiv c hfunC hderC ((mapAlgHom g).comp F)).2 (c i) =
    g ((coordinatePairEquiv c hfunA hderA F).2 (c i))
  rw [coordinatePairEquiv_snd_apply, coordinatePairEquiv_snd_apply]
  exact snd_mapAlgHom g (F (c i))

/-- Bijective algebra-map coordinates into `A` and bijective derivation
coordinates along every map into `A` give bijective algebra-map coordinates
into `A[ε]`, for the fixed source algebra and family. -/
lemma bijective_coordinates (hfun : Function.Bijective (AlgHom.coordinates R A c))
    (hder : ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ)) :
    Function.Bijective (AlgHom.coordinates R (DualNumber A) c) := by
  have h (F : B →ₐ[R] DualNumber A) : AlgHom.coordinates R (DualNumber A) c F =
      fun i ↦ ((coordinatePairEquiv c hfun hder F).1 (c i),
        (coordinatePairEquiv c hfun hder F).2 (c i)) := by
    funext i
    rw [coordinatePairEquiv_snd_apply]
    rfl
  have hpair : Function.Bijective fun p : (B →ₐ[R] A) × (B →ₐ[R] A) ↦
      fun i ↦ (p.1 (c i), p.2 (c i)) := by
    refine ⟨fun p q hpq ↦ Prod.ext (hfun.1 (funext fun i ↦ congrArg Prod.fst (congrFun hpq i)))
      (hfun.1 (funext fun i ↦ congrArg Prod.snd (congrFun hpq i))), fun v ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hfun.2 fun i ↦ (v i).1
    obtain ⟨ψ, hψ⟩ := hfun.2 fun i ↦ (v i).2
    exact ⟨(φ, ψ), funext fun i ↦ Prod.ext (congrFun hφ i) (congrFun hψ i)⟩
  rw [show AlgHom.coordinates R (DualNumber A) c =
      (fun p : (B →ₐ[R] A) × (B →ₐ[R] A) ↦ fun i ↦ (p.1 (c i), p.2 (c i))) ∘
        coordinatePairEquiv c hfun hder from funext h]
  exact hpair.comp (coordinatePairEquiv c hfun hder).bijective

/-- Given bijective algebra-map coordinates into `A`, algebra-map coordinates
into `A[ε]` are bijective exactly when derivation coordinates along every
`φ : B →ₐ[R] A` are bijective. -/
lemma bijective_coordinates_iff (hfun : Function.Bijective (AlgHom.coordinates R A c)) :
    Function.Bijective (AlgHom.coordinates R (DualNumber A) c) ↔
      ∀ φ : B →ₐ[R] A, Function.Bijective (coordinates c φ) :=
  ⟨fun h φ ↦ ⟨Derivation.Along.coordinates_injective_of_dual c h.1 φ,
      Derivation.Along.coordinates_surjective_of_dual c hfun.1 h.2 φ⟩,
    bijective_coordinates hfun⟩

end DualNumber

namespace Derivation.Along

variable {R : Type uR} {B : Type uB} {A : Type uA}
  [CommSemiring R] [CommSemiring B] [CommRing A] [Algebra R B] [Algebra R A]
  {ι : Type uι} (c : ι → B)

/-- For a commutative ring `A`, if derivation coordinates on `c` are injective
along every `ψ : B →ₐ[R] A`, they are injective along every `φ : B →ₐ[R] A[ε]`.
First coefficients agree by uniqueness over `A`; the difference of second
coefficients is a derivation along the reduction of `φ` with zero coordinates. -/
lemma coordinates_dual_injective
    (hder : ∀ φ : B →ₐ[R] A, Function.Injective (coordinates c φ))
    (φ : B →ₐ[R] DualNumber A) :
    Function.Injective (coordinates c φ) := by
  intro d e h
  have hfst : fst d = fst e :=
    hder _ (funext fun i ↦ congrArg TrivSqZeroExt.fst (congrFun h i))
  have hq : sndSub d e hfst = 0 := by
    apply hder (DualNumber.baseAlgHom φ)
    funext i
    change (d (c i)).snd - (e (c i)).snd = 0
    exact sub_eq_zero.mpr (congrArg TrivSqZeroExt.snd (congrFun h i))
  let := (DualNumber.baseAlgHom φ).toRingHom.toModule
  apply ext
  intro b
  apply TrivSqZeroExt.ext
  · exact Derivation.congr_fun hfst b
  · have hb : (d b).snd - (e b).snd = 0 := Derivation.congr_fun hq b
    exact sub_eq_zero.mp hb

end Derivation.Along
