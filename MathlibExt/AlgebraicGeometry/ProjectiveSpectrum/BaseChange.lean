/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Proj and base change: a local criterion

Let `𝒜` be an `ℕ`-grading of an `R`-algebra `A`, `ℬ` an `ℕ`-grading of an `S`-algebra `B`, with
`R → S`, and `φ : A → B` a graded ring map inducing `Proj.map φ : Proj ℬ ⟶ Proj 𝒜`. We give a
local criterion for the square
```
Proj ℬ ──Proj.map φ──→ Proj 𝒜
  │                       │
Spec S ──────────────→ Spec R
```
(vertical arrows: `Proj → Spec (degree 0) → Spec` of the base) to be a pullback: it suffices that
the basic opens `D₊(sᵢ)` of a family of homogeneous elements of positive degree cover `Proj 𝒜`, and
that for each `i` the square of rings `R → S`, `R → A_(sᵢ)`, `A_(sᵢ) → B_(φ sᵢ)`, `S → B_(φ sᵢ)` is
a pushout (that is, `S ⊗[R] A_(sᵢ) ≅ B_(φ sᵢ)`). This is the argument of the Stacks Project,
Lemma 27.11.6: "look at what happens over the standard opens `D₊(f)`".

## Main results

* `AlgebraicGeometry.Proj.isPullback_awayι_map`: `D₊(φ s) = (Proj.map φ)⁻¹ D₊(s)`, as a pullback
  square of the charts `Proj.awayι`.
* `AlgebraicGeometry.Proj.isPullback_map_of_isPushout`: the local criterion.
* `AlgebraicGeometry.Proj.isPushout_away_of_ringEquiv`: transport of the chart pushout condition
  along ring isomorphisms `A_(s) ≃ A'`, `B_(φ s) ≃ B'`.
* `CommRingCat.isPushout_of_inverse`: a square of commutative rings is a pushout if
  `S ⊗[R] A → B` has an explicit inverse.

## References

* Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2>.
* Stacks Project, Tag 01MY (Lemma 27.11.1), <https://stacks.math.columbia.edu/tag/01MY>.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization TensorProduct

universe u

namespace CommRingCat

/-- **Recognizing a pushout of commutative rings.** Let `R → S`, `R → A` be ring maps and
`iS : S → B`, `iA : A → B` with `iS ∘ (R → S) = iA ∘ (R → A)`. Suppose `ψ : B → S ⊗[R] A` sends
`iS s ↦ s ⊗ 1` and `iA a ↦ 1 ⊗ a`, and that `iS`, `iA` are jointly epimorphic among ring
endomorphisms of `B` (an endomorphism of `B` fixing the images of `iS` and `iA` is the identity).
Then the square is a pushout in `CommRingCat`, i.e. `S ⊗[R] A ≅ B`. -/
theorem isPushout_of_inverse {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Algebra R S] [Algebra R A] (iS : S →+* B) (iA : A →+* B)
    (hcomm : iS.comp (algebraMap R S) = iA.comp (algebraMap R A))
    (ψ : B →+* S ⊗[R] A) (hψS : ψ.comp iS = Algebra.TensorProduct.includeLeftRingHom)
    (hψA : ψ.comp iA = Algebra.TensorProduct.includeRight.toRingHom)
    (hext : ∀ g : B →+* B, g.comp iS = iS → g.comp iA = iA → g = RingHom.id B) :
    IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom iS) (CommRingCat.ofHom iA) := by
  let _ : Algebra R B := (iA.comp (algebraMap R A)).toAlgebra
  let τ : S ⊗[R] A →ₐ[R] B := Algebra.TensorProduct.lift
    { iS with commutes' := fun r => RingHom.congr_fun hcomm r }
    { iA with commutes' := fun r => rfl } (fun _ _ => Commute.all _ _)
  have hτ : ∀ s a, τ (s ⊗ₜ a) = iS s * iA a := fun s a => by
    simp [τ, Algebra.TensorProduct.lift_tmul]
  have h1 : τ.toRingHom.comp ψ = RingHom.id B := by
    refine hext _ (RingHom.ext fun s => ?_) (RingHom.ext fun a => ?_)
    · have := RingHom.congr_fun hψS s
      simp only [RingHom.comp_apply] at this ⊢
      rw [this]
      simp [hτ]
    · have := RingHom.congr_fun hψA a
      simp only [RingHom.comp_apply] at this ⊢
      rw [this]
      simp [hτ]
  have h2 : ψ.comp τ.toRingHom = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hτ, map_mul,
        RingHom.id_apply]
      rw [show ψ (iS s) = s ⊗ₜ 1 from RingHom.congr_fun hψS s,
        show ψ (iA a) = 1 ⊗ₜ a from RingHom.congr_fun hψA a, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    | add x y hx hy => simp only [map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]
  let e : S ⊗[R] A ≃+* B := RingEquiv.ofRingHom τ.toRingHom ψ h1 h2
  refine IsPushout.of_iso (CommRingCat.isPushout_tensorProduct R S A) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) e.toCommRingCatIso ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · ext s
    simp [e, hτ]
  · ext a
    simp [e, hτ]

end CommRingCat

namespace HomogeneousLocalization

variable {ι B σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B] [AddCommMonoid ι]
  [DecidableEq ι] (ℬ : ι → σ) [GradedRing ℬ]

/-- The ring isomorphism `B_(s) ≃ B_(t)` of degree `0` localizations induced by an equality
`s = t`. -/
def Away.congr {s t : B} (h : s = t) : Away ℬ s ≃+* Away ℬ t := by
  subst h; exact RingEquiv.refl _

/-- For `s = t` with `s ∈ ℬ d` and `a ∈ ℬ (n • d)`, `Away.congr` sends `a / s ^ n` to
`a / t ^ n`. -/
theorem Away.congr_mk {s t : B} (h : s = t) {d : ι} (hs : s ∈ ℬ d) (n : ℕ) (a : B)
    (ha : a ∈ ℬ (n • d)) :
    Away.congr ℬ h (Away.mk ℬ hs n a ha) = Away.mk ℬ (h ▸ hs) n a ha := by
  subst h; rfl

/-- `Away.congr` is compatible with the maps from the degree `0` part. -/
theorem Away.congr_fromZeroRingHom {s t : B} (h : s = t) (x : ℬ 0) :
    Away.congr ℬ h (fromZeroRingHom ℬ (Submonoid.powers s) x) =
      fromZeroRingHom ℬ (Submonoid.powers t) x := by
  subst h; rfl

end HomogeneousLocalization

/-- Transport of the chart `Proj.awayι` of a homogeneous element of positive degree `d` along an
equality `s = t`. -/
theorem AlgebraicGeometry.Proj.awayι_congr {B σ : Type u} [CommRing B] [SetLike σ B]
    [AddSubgroupClass σ B] (ℬ : ℕ → σ) [GradedRing ℬ] {s t : B} (h : s = t) {d : ℕ}
    (hs : s ∈ ℬ d) (hd : 0 < d) :
    awayι ℬ t (h ▸ hs) hd =
      Spec.map (CommRingCat.ofHom (Away.congr ℬ h).toRingHom) ≫ awayι ℬ s hs hd := by
  subst h
  change _ = Spec.map (𝟙 _) ≫ _
  rw [Spec.map_id, Category.id_comp]

namespace AlgebraicGeometry.Proj

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra S B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (φ : 𝒜 →+*ᵍ ℬ)
  (hφ : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜))

omit [Algebra R S] in
/-- **The preimage of a basic open under `Proj.map`.** For a graded ring map `φ : A → B` inducing
`Proj.map φ : Proj ℬ ⟶ Proj 𝒜` and a homogeneous `s` of positive degree, the square formed by the
charts `Proj.awayι` of `D₊(φ s)` and `D₊(s)`, `Spec` of the induced map `A_(s) → B_(φ s)` and
`Proj.map φ` is a pullback square (Stacks Project, Lemma 27.11.1, Tag 01MY:
`r_ψ⁻¹(D₊(f)) = D₊(ψ(f))`). -/
theorem isPullback_awayι_map {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map φ s))) (awayι ℬ (φ s) (φ.map_mem hs) hd)
      (awayι 𝒜 s hs hd) (Proj.map φ hφ) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (awayι_comp_map φ hφ hd s hs) ?_
  rw [opensRange_awayι, opensRange_awayι, map_preimage_basicOpen]

/-- For a homogeneous `s` of positive degree `d`, the chart `Spec A_(s) → Proj 𝒜` followed by
`Proj 𝒜 → Spec 𝒜₀ → Spec R` is `Spec` of `R → 𝒜₀ → A_(s)`. -/
theorem awayι_toSpecZero_algebraMap {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d) :
    awayι 𝒜 s hs hd ≫ toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0))) =
      Spec.map (CommRingCat.ofHom ((fromZeroRingHom 𝒜 (Submonoid.powers s)).comp
        (algebraMap R (𝒜 0)))) := by
  rw [awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- **Local criterion for `Proj` and base change.** Let `𝒜` grade the `R`-algebra `A`, `ℬ` grade
the `S`-algebra `B`, `R → S` a ring map and `φ : A → B` a graded ring map satisfying the irrelevant
ideal condition of `Proj.map`. Let `sᵢ ∈ 𝒜_{dᵢ}`, `dᵢ > 0`, be homogeneous elements whose basic
opens `D₊(sᵢ)` cover `Proj 𝒜`, and suppose that for every `i` the square of rings
`R → S`, `R → 𝒜₀ → A_(sᵢ)`, `A_(sᵢ) → B_(φ sᵢ)`, `S → ℬ₀ → B_(φ sᵢ)` is a pushout in
`CommRingCat`. Then
```
Proj ℬ ──Proj.map φ──→ Proj 𝒜
  │                       │
Spec S ──────────────→ Spec R
```
is a pullback square of schemes.

Source: Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2>,
whose proof is this local check over the standard opens. The source assumes
`B = R' ⊗_R A`; here that hypothesis is replaced by the chartwise pushout condition (which it
implies), required only on a covering family of charts. -/
theorem isPullback_map_of_isPushout {ι : Type*} (s : ι → A) (d : ι → ℕ)
    (hs : ∀ i, s i ∈ 𝒜 (d i)) (hd : ∀ i, 0 < d i)
    (hcov : ∀ x : Proj 𝒜, ∃ i, x ∈ basicOpen 𝒜 (s i))
    (hpush : ∀ i, IsPushout
      (CommRingCat.ofHom ((fromZeroRingHom 𝒜 (Submonoid.powers (s i))).comp (algebraMap R (𝒜 0))))
      (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (Away.map φ (s i)))
      (CommRingCat.ofHom ((fromZeroRingHom ℬ (Submonoid.powers (φ (s i)))).comp
        (algebraMap S (ℬ 0))))) :
    IsPullback (Proj.map φ hφ) (toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (ℬ 0))))
      (toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let 𝒰 : (Proj 𝒜).OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i => Spec (CommRingCat.of (Away 𝒜 (s i))))
    (fun i => awayι 𝒜 (s i) (hs i) (hd i)) (fun x => by
      obtain ⟨i, hi⟩ := hcov x
      rw [← opensRange_awayι 𝒜 (s i) (hs i) (hd i)] at hi
      obtain ⟨y, hy⟩ := hi
      exact ⟨i, y, hy⟩)
  refine Scheme.isPullback_of_openCover _ _ _ _ 𝒰 fun (i : ι) => ?_
  have h1 := (isPullback_awayι_map φ hφ (hs i) (hd i)).flip
  have h2 := isPullback_SpecMap_of_isPushout _ _ _ _ (hpush i)
  refine IsPullback.of_iso h2 h1.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans h1.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    change _ = h1.isoPullback.hom ≫ pullback.fst _ _ ≫ _
    rw [IsPullback.isoPullback_hom_fst_assoc, awayι_toSpecZero_algebraMap]
  · exact (Category.comp_id _).trans
      ((awayι_toSpecZero_algebraMap (hs i) (hd i)).symm.trans (Category.id_comp _).symm)
  · simp


/-- **Transporting the chart condition.** If `A_(s) ≃ A'` and `B_(φ s) ≃ B'` are ring
isomorphisms compatible with the maps from `R` and `S` and carrying `A_(s) → B_(φ s)` to
`g : A' → B'`, and the square `R → A'`, `R → S`, `g`, `S → B'` is a pushout, then so is the chart
square of `isPullback_map_of_isPushout` at `s`. -/
theorem isPushout_away_of_ringEquiv {s : A} {A' B' : Type u} [CommRing A'] [CommRing B']
    [Algebra R A'] [Algebra S B'] (g : A' →+* B') (eA : Away 𝒜 s ≃+* A')
    (eB : Away ℬ (φ s) ≃+* B')
    (h₁ : ∀ r, eA (fromZeroRingHom 𝒜 _ (algebraMap R (𝒜 0) r)) = algebraMap R A' r)
    (h₂ : ∀ x, eB (Away.map φ s x) = g (eA x))
    (h₃ : ∀ t, eB (fromZeroRingHom ℬ _ (algebraMap S (ℬ 0) t)) = algebraMap S B' t)
    (hP : IsPushout (CommRingCat.ofHom (algebraMap R A')) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom g) (CommRingCat.ofHom (algebraMap S B'))) :
    IsPushout
      (CommRingCat.ofHom ((fromZeroRingHom 𝒜 (Submonoid.powers s)).comp (algebraMap R (𝒜 0))))
      (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (Away.map φ s))
      (CommRingCat.ofHom ((fromZeroRingHom ℬ (Submonoid.powers (φ s))).comp
        (algebraMap S (ℬ 0)))) := by
  refine IsPushout.of_iso hP (Iso.refl _) eA.symm.toCommRingCatIso (Iso.refl _)
    eB.symm.toCommRingCatIso ?_ ?_ ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun r => eA.injective ?_)
    simp [h₁]
  · rfl
  · refine CommRingCat.hom_ext (RingHom.ext fun a => eB.injective ?_)
    obtain ⟨x, rfl⟩ := eA.surjective a
    simp [h₂]
  · refine CommRingCat.hom_ext (RingHom.ext fun t => eB.injective ?_)
    simp [h₃]

end AlgebraicGeometry.Proj
