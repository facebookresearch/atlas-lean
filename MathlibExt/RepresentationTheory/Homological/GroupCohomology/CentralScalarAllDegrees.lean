/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CentralScalar
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs

/-!
# Group cohomology vanishes in all degrees when a central element acts by a scalar

Let `A` be a `k`-linear representation of a group `G` and let `z` lie in the centre of `G`.
Then `z` acts on `A` by an endomorphism of representations `Rep.centralHom A z hz : A ⟶ A`, and
the map it induces on every `Hⁿ(G, A)` is the identity
(`groupCohomology.map_centralHom_eq_id`): this is the statement that the inner automorphism of
`G` given by `z`, which is the identity of `G`, together with the action of `z` on `A`, acts
trivially on group cohomology. Consequently, if `z` acts on `A` as multiplication by `c ∈ k`
and `c - 1` is a unit, then `Hⁿ(G, A) = 0` for all `n`
(`groupCohomology.isZero_of_central_smul`).

For a commutative ring `R` in which `2` is a unit, the homothety `2 · 1` of `GL_n(R)` is central
and acts on `Rⁿ` by `2`, so `Hⁿ(GL_n(R), Rⁿ) = 0` for all `n`
(`Matrix.GeneralLinearGroup.isZero_groupCohomology_stdRep`); in particular for `GL₂(ℤ/pℤ)`
acting on `(ℤ/pℤ)²`, `p` an odd prime
(`Matrix.GeneralLinearGroup.isZero_groupCohomology_stdRep_zmod`). This is the vanishing
`Hⁿ(𝒢, E_p) = 0` of Gross's Proposition 9.1 in the case where `𝒢 ≅ GL₂(ℤ/pℤ)` acts on
`E_p ≅ (ℤ/pℤ)²`.

## Proof

Dimension shifting (`groupCohomology.map_eq_map_of_naturality`): two families of
endomorphisms `F A, F' A : A ⟶ A`, natural in `A`, that induce the same map on `H⁰` of every
representation induce the same map on every `Hⁿ`. Embed `A` into the coinduced representation
`I = Coind_{⊥}^{G} A` (functions `G → A`, with `G` acting by right translation) by
`a ↦ (x ↦ x • a)`, and let `Q` be the cokernel. By Shapiro's lemma `Hⁿ⁺¹(G, I) ≅ Hⁿ⁺¹(⊥, A) = 0`,
so the connecting map `Hⁿ(G, Q) → Hⁿ⁺¹(G, A)` is surjective, and it commutes with the maps
induced by `F` and `F'` because these are natural. Apply this to `F A = ρ_A(z) - 1` and
`F' A = 0`: `ρ_A(z)` is the identity on invariants. When `z` acts by `c`, the endomorphism
`ρ_A(z) - 1 = (c - 1) · 1` is an isomorphism inducing `0` on `Hⁿ(G, A)`, so `Hⁿ(G, A) = 0`.

The argument is the standard one through the triviality of inner automorphisms on cohomology,
specialised to a central element, and is self-contained here: only the long exact sequence,
Shapiro's lemma and the description of `H⁰` from Mathlib are used.

## References

* B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic*
  (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991,
  235–256: §9, Proposition 9.1 and its proof, p. 250 ("We have `Hⁿ(𝒢, E_p) = 0` for all
  `n ≥ 0`."), as cited on the planned page of the Kolyvagin decomposition; the source was not
  read for this file.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits

universe w u v

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- The action of an element `z` of the centre of `G` on a representation `A`, as an
endomorphism of representations `A ⟶ A`. -/
noncomputable def centralHom (A : Rep.{w} k G) (z : G) (hz : z ∈ Subgroup.center G) : A ⟶ A :=
  Rep.ofHom (X := A) (ρ := A.ρ) (σ := A.ρ)
    ⟨A.ρ z, fun g => LinearMap.ext fun v => by
      change (A.ρ z * A.ρ g) v = (A.ρ g * A.ρ z) v
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz g]⟩

/-- `Rep.centralHom A z hz` acts as `z` does. -/
theorem centralHom_hom_apply (A : Rep.{w} k G) {z : G} (hz : z ∈ Subgroup.center G) (a : A) :
    (centralHom A z hz).hom a = A.ρ z a :=
  rfl

/-- `Rep.centralHom` is natural: every morphism of representations commutes with the action
of an element of the centre. -/
theorem centralHom_comm {A B : Rep.{w} k G} (f : A ⟶ B) {z : G} (hz : z ∈ Subgroup.center G) :
    f ≫ centralHom B z hz = centralHom A z hz ≫ f := by
  ext a
  exact (Rep.hom_comm_apply f z a).symm

end Rep

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The embedding `a ↦ (x ↦ x • a)` of `A` into the representation coinduced from the trivial
subgroup. -/
private noncomputable def coindι (A : Rep.{u} k G) :
    A ⟶ Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A) :=
  Rep.ofHom (X := A) (ρ := A.ρ)
    ⟨{ toFun := fun a => ⟨fun x => A.ρ x a, fun s h => by simp⟩
       map_add' := fun a b => by ext; simp
       map_smul' := fun c a => by ext; simp },
     fun g => by
      ext a x
      change A.ρ x (A.ρ g a) = A.ρ (x * g) a
      rw [map_mul]
      rfl⟩

private theorem mono_coindι (A : Rep.{u} k G) : Mono (coindι A) := by
  rw [Rep.mono_iff_injective]
  intro a b h
  have h1 := congrFun (congrArg Subtype.val h) 1
  simpa [coindι] using h1

private theorem isZero_coind_succ (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupCohomology
      (Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)) (n + 1)) :=
  (isZero_groupCohomology_succ_of_subsingleton _ n).of_iso (coindIso _ (n + 1))

/-- The short exact sequence `0 ⟶ A ⟶ Coind A ⟶ coker ⟶ 0`. -/
private noncomputable def coindSC (A : Rep.{u} k G) : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (coindι A) (cokernel.π (coindι A)) (cokernel.condition _)

private theorem coindSC_shortExact (A : Rep.{u} k G) : (coindSC A).ShortExact :=
  have := mono_coindι A
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    this (coequalizer.π_epi)

private theorem map_zero' (A : Rep.{u} k G) (n : ℕ) :
    map (MonoidHom.id G) (0 : A ⟶ A) n = 0 := by
  change HomologicalComplex.homologyMap (cochainsMap _ 0) n = 0
  rw [cochainsMap_zero, HomologicalComplex.homologyMap_zero]

/-- **Dimension shifting for natural endomorphisms.** Let `F A, F' A : A ⟶ A` be endomorphisms
of every `k`-linear representation `A` of `G`, natural in `A`. If `F A` and `F' A` induce the
same map on `H⁰(G, A)` for every `A`, then they induce the same map on `Hⁿ(G, A)` for every `n`
and every `A`. -/
theorem map_eq_map_of_naturality (F F' : ∀ A : Rep.{u} k G, A ⟶ A)
    (hF : ∀ {A B : Rep.{u} k G} (f : A ⟶ B), f ≫ F B = F A ≫ f)
    (hF' : ∀ {A B : Rep.{u} k G} (f : A ⟶ B), f ≫ F' B = F' A ≫ f)
    (h0 : ∀ A, map (MonoidHom.id G) (F A) 0 = map (MonoidHom.id G) (F' A) 0) (n : ℕ)
    (A : Rep.{u} k G) : map (MonoidHom.id G) (F A) n = map (MonoidHom.id G) (F' A) n := by
  induction n generalizing A with
  | zero => exact h0 A
  | succ n ih =>
    let S := coindSC A
    have hS : S.ShortExact := coindSC_shortExact A
    let φ : S ⟶ S :=
      { τ₁ := F A, τ₂ := F S.X₂, τ₃ := F S.X₃, comm₁₂ := (hF _).symm,
        comm₂₃ := (hF _).symm }
    let φ' : S ⟶ S :=
      { τ₁ := F' A, τ₂ := F' S.X₂, τ₃ := F' S.X₃, comm₁₂ := (hF' _).symm,
        comm₂₃ := (hF' _).symm }
    have := epi_δ_of_isZero hS n (isZero_coind_succ A n)
    refine (cancel_epi (δ hS n (n + 1) rfl)).1 ?_
    have e := δ_naturality hS hS φ n (n + 1) rfl
    have e' := δ_naturality hS hS φ' n (n + 1) rfl
    exact e.trans ((congrArg (· ≫ δ hS n (n + 1) rfl) (ih S.X₃)).trans e'.symm)

/-- **A central element acts trivially on group cohomology.** If `z` lies in the centre of `G`,
the endomorphism `A ⟶ A` given by the action of `z` induces the identity on `Hⁿ(G, A)` for every
`n`. This is the triviality on cohomology of the pair formed by conjugation by `z` (the identity
of `G`) and the action of `z` on `A`. -/
theorem map_centralHom_eq_id (A : Rep.{u} k G) {z : G} (hz : z ∈ Subgroup.center G) (n : ℕ) :
    map (MonoidHom.id G) (Rep.centralHom A z hz) n = 𝟙 _ := by
  rw [← map_id]
  refine map_eq_map_of_naturality (fun A => Rep.centralHom A z hz) (fun A => 𝟙 A)
    (fun f => Rep.centralHom_comm f hz) (fun f => by simp) (fun B => ?_) n A
  rw [← cancel_mono (H0Iso B).hom, map_id_comp_H0Iso_hom, map_id_comp_H0Iso_hom]
  congr 1
  ext x
  apply Subtype.ext
  change B.ρ z x.1 = x.1
  exact (Representation.mem_invariants B.ρ _).1 x.2 z

/-- **`Hⁿ` vanishes in all degrees when a central element acts by a scalar `c` with `c - 1` a
unit.** If `z` lies in the centre of `G` and acts on `A` as multiplication by `c ∈ k`, and
`c - 1` is a unit of `k`, then `Hⁿ(G, A) = 0` for every `n`. -/
theorem isZero_of_central_smul (A : Rep.{u} k G) {z : G} (hz : z ∈ Subgroup.center G) {c : k}
    (hc : IsUnit (c - 1)) (hρ : ∀ v, A.ρ z v = c • v) (n : ℕ) :
    IsZero (groupCohomology A n) := by
  let ψ : ∀ B : Rep.{u} k G, B ⟶ B := fun B => Rep.centralHom B z hz - 𝟙 B
  have hψ : ∀ {B C : Rep.{u} k G} (f : B ⟶ C), f ≫ ψ C = ψ B ≫ f := fun f => by
    simp only [ψ, Preadditive.comp_sub, Preadditive.sub_comp, Rep.centralHom_comm f hz,
      Category.comp_id, Category.id_comp]
  have h0 : map (MonoidHom.id G) (ψ A) n = 0 := by
    have := map_eq_map_of_naturality ψ (fun B => 0) hψ (fun f => by simp) (fun B => ?_) n A
    · rw [this, map_zero']
    · rw [map_zero', ← cancel_mono (H0Iso B).hom, map_id_comp_H0Iso_hom, zero_comp]
      rw [show (Rep.invariantsFunctor k G).map (ψ B) = 0 from ?_, comp_zero]
      ext x
      apply Subtype.ext
      change B.ρ z x.1 - x.1 = (0 : B)
      rw [(Representation.mem_invariants B.ρ _).1 x.2 z, sub_self]
  obtain ⟨u, hu⟩ := hc
  have hψA : ∀ a, (ψ A).hom a = (c - 1) • a := fun a => by
    simp [ψ, Rep.sub_hom, Rep.centralHom_hom_apply, hρ, sub_smul]
  have : IsIso (ψ A) := by
    have : Mono (ψ A) := by
      rw [Rep.mono_iff_injective]
      intro a b h
      rw [hψA, hψA, ← hu] at h
      have h' := congrArg (fun v => (↑u⁻¹ : k) • v) h
      simpa only [smul_smul, Units.inv_mul, one_smul] using h'
    have : Epi (ψ A) := by
      rw [Rep.epi_iff_surjective]
      intro b
      refine ⟨(↑u⁻¹ : k) • b, ?_⟩
      rw [hψA, ← hu, smul_smul, Units.mul_inv, one_smul]
    exact isIso_of_mono_of_epi _
  have : IsIso (map (MonoidHom.id G) (ψ A) n) := by
    rw [← functor_map]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  exact (IsIso.hom_inv_id _).symm.trans
    ((congrArg (· ≫ inv (map (MonoidHom.id G) (ψ A) n)) h0).trans zero_comp)

end groupCohomology

namespace Matrix.GeneralLinearGroup

/-- **`Hᵐ(GL_n(R), Rⁿ) = 0` for all `m` when `2` is a unit of `R`.** For a commutative ring `R`
with `2 ∈ Rˣ` and the standard representation of `GL_n(R)` on `n → R`, every cohomology group
`Hᵐ` vanishes: the central homothety `2 · 1` acts by `2`, and `2 - 1 = 1`. -/
theorem isZero_groupCohomology_stdRep (n R : Type u) [Fintype n] [DecidableEq n] [CommRing R]
    (h2 : IsUnit (2 : R)) (m : ℕ) :
    IsZero (groupCohomology (Rep.of (stdRep n R)) m) := by
  obtain ⟨u, hu⟩ := h2
  have hz : scalar n u ∈ Subgroup.center (GL n R) :=
    Subgroup.mem_center_iff.2 fun g => (scalar_commute u g).symm
  have hρ : ∀ v, (Rep.of (stdRep n R)).ρ (scalar n u) v = (2 : R) • v := fun v => by
    simp [scalar, hu]
  have hc : IsUnit ((2 : R) - 1) := by norm_num
  exact groupCohomology.isZero_of_central_smul _ hz hc hρ m

/-- **`Hⁿ(GL₂(ℤ/pℤ), (ℤ/pℤ)²) = 0` for all `n` and every odd prime `p`**, for the standard
representation of `GL₂(ℤ/pℤ)` on `Fin 2 → ℤ/pℤ`. -/
theorem isZero_groupCohomology_stdRep_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    IsZero (groupCohomology (Rep.of (stdRep (Fin 2) (ZMod p))) m) := by
  refine isZero_groupCohomology_stdRep (Fin 2) (ZMod p) (isUnit_iff_ne_zero.2 fun h => hp ?_) m
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h'

end Matrix.GeneralLinearGroup

end
