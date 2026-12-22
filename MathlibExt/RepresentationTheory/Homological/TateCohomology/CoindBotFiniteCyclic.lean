/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Tate cohomology of coinduced representations of finite cyclic groups

Let `R` be a commutative ring, `G` a finite cyclic group and `B` a representation of the trivial
subgroup `⊥` of `G`, that is, an `R`-module. The representation
`Rep.coind (⊥ : Subgroup G).subtype B` coinduced from `B` is the `R`-module of functions `G → B`,
on which `h : G` acts by `(h • f) x = f (x * h)`. This file shows that all its Tate cohomology
groups vanish (`TateCohomology.isZero_tateCohomology_coind_bot`).

For a generator `g` of `G`, the Tate cohomology of a representation `M` of `G` is, in every
degree, the homology of `M --N--> M --(ρ(g) - 1)--> M` or of `M --(ρ(g) - 1)--> M --N--> M`,
with `N` the norm map: Mathlib's `Rep.FiniteCyclicGroup` isomorphisms give this away from
degrees `0` and `-1`, and the Tate complex gives it in those two degrees. So the Tate cohomology
of `M` vanishes as soon as `range N = ker (ρ(g) - 1)` and `range (ρ(g) - 1) = ker N`, which hold
for the coinduced representation by a computation with functions.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TateCohomology

section CommGroup

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

/-- The norm map of `A`, followed by the degree-zero cochain differential. -/
private noncomputable abbrev zeroSC (A : Rep R G) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk A.norm.asHom.toModuleCatHom
    (groupCohomology.d₀₁ A) (Rep.norm_comp_d_eq_zero A)

/-- The degree-one chain differential of `A`, followed by the norm map. -/
private noncomputable abbrev negOneSC (A : Rep R G) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (groupHomology.d₁₀ A)
    A.norm.asHom.toModuleCatHom (Rep.comp_eq_zero A)

/-- The short complex of the Tate complex at degree `0`, identified with `zeroSC A`. -/
private noncomputable def zeroNormIso (A : Rep R G) :
    (tateComplex A).sc' (-1) 0 1 ≅ zeroSC A :=
  ShortComplex.isoMk (groupHomology.chainsIso₀ A)
    (groupCohomology.cochainsIso₀ A) (groupCohomology.cochainsIso₁ A)
    (by
      change (groupHomology.chainsIso₀ A).hom ≫ A.norm.asHom.toModuleCatHom =
        A.tateNorm ≫ (groupCohomology.cochainsIso₀ A).hom
      rw [Rep.tateNorm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (groupCohomology.comp_d₀₁_eq A)

/-- The short complex of the Tate complex at degree `-1`, identified with `negOneSC A`. -/
private noncomputable def negOneNormIso (A : Rep R G) :
    (tateComplex A).sc' (-2) (-1) 0 ≅ negOneSC A :=
  ShortComplex.isoMk (groupHomology.chainsIso₁ A)
    (groupHomology.chainsIso₀ A) (groupCohomology.cochainsIso₀ A)
    (groupHomology.comp_d₁₀_eq A)
    (by
      change (groupHomology.chainsIso₀ A).hom ≫ A.norm.asHom.toModuleCatHom =
        A.tateNorm ≫ (groupCohomology.cochainsIso₀ A).hom
      rw [Rep.tateNorm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- For a generator `g` of `G`, the Tate cohomology of `M` vanishes in every degree when
`range N = ker (ρ(g) - 1)` and `range (ρ(g) - 1) = ker N`. -/
private theorem isZero_of_range_eq_ker (M : Rep R G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (h₁ : LinearMap.range M.norm.asHom.hom.toLinearMap =
      LinearMap.ker (Rep.applyAsHom M g - 𝟙 M).hom.toLinearMap)
    (h₂ : LinearMap.range (Rep.applyAsHom M g - 𝟙 M).hom.toLinearMap =
      LinearMap.ker M.norm.asHom.hom.toLinearMap)
    (n : ℤ) : IsZero (tateCohomology M n) := by
  classical
  have key : ∀ S : ShortComplex (ModuleCat R),
      LinearMap.range S.f.hom = LinearMap.ker S.g.hom → IsZero S.homology := fun S h ↦
    S.exact_iff_isZero_homology.1 ((ShortComplex.moduleCat_exact_iff_range_eq_ker S).2 h)
  have hE : IsZero (Rep.FiniteCyclicGroup.normHomCompSub M g).homology := key _ h₁
  have hO : IsZero (Rep.FiniteCyclicGroup.subCompNormHom M g).homology := key _ h₂
  have h0 : IsZero (tateCohomology M 0) := by
    refine IsZero.of_iso ?_ (((tateComplex M).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).trans
      (ShortComplex.homologyMapIso (zeroNormIso M)))
    refine key _ ?_
    change LinearMap.range M.norm.asHom.hom.toLinearMap =
      LinearMap.ker (groupCohomology.d₀₁ M).hom
    rw [h₁, groupCohomology.d₀₁_ker_eq_invariants]
    ext x
    simpa [Rep.sub_hom, sub_eq_zero] using
      (Representation.mem_invariants_iff_of_forall_mem_zpowers M.ρ g hg x).symm
  have hm1 : IsZero (tateCohomology M (-1)) := by
    refine IsZero.of_iso ?_
      (((tateComplex M).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).trans
        (ShortComplex.homologyMapIso (negOneNormIso M)))
    refine key _ ?_
    change LinearMap.range (groupHomology.d₁₀ M).hom =
      LinearMap.ker M.norm.asHom.hom.toLinearMap
    rw [← h₂, groupHomology.range_d₁₀_eq_coinvariantsKer,
      Representation.FiniteCyclicGroup.coinvariantsKer_eq_range M.ρ g hg]
    ext x
    simp [Rep.sub_hom]
  obtain ⟨i, rfl | rfl⟩ := n.eq_nat_or_neg
  · rcases i with _ | j
    · exact h0
    · have : NeZero (j + 1) := ⟨by omega⟩
      refine IsZero.of_iso ?_ ((isoGroupCohomology (R := R) (G := G) (j + 1)).app M)
      rcases Nat.even_or_odd (j + 1) with he | ho
      · exact hE.of_iso (Rep.FiniteCyclicGroup.groupCohomologyIsoEven M g hg (j + 1) he)
      · exact hO.of_iso (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd M g hg (j + 1) ho)
  · rcases i with _ | _ | j
    · simpa using h0
    · simpa using hm1
    · have : NeZero (j + 1) := ⟨by omega⟩
      refine IsZero.of_iso ?_ ((isoGroupHomology (R := R) (G := G) (-((j + 2 : ℕ) : ℤ)) (j + 1)
        (by push_cast; ring)).app M)
      rcases Nat.even_or_odd (j + 1) with he | ho
      · exact hO.of_iso (Rep.FiniteCyclicGroup.groupHomologyIsoEven M g hg (j + 1) he)
      · exact hE.of_iso (Rep.FiniteCyclicGroup.groupHomologyIsoOdd M g hg (j + 1) ho)

section Coind

variable (B : Rep.{u} R (⊥ : Subgroup G))

omit [Fintype G] in
/-- Every function `G → B` lies in the module underlying the coinduction from `⊥`. -/
private lemma mem_coindV_bot (f : G → B) : f ∈ B.ρ.coindV (⊥ : Subgroup G).subtype := by
  rintro ⟨g, hg⟩ h
  rw [Subgroup.mem_bot] at hg
  subst hg
  have h1 : (⟨1, hg⟩ : (⊥ : Subgroup G)) = 1 := rfl
  rw [h1]
  simp

omit [Fintype G] in
private lemma coind_bot_ρ_apply (h : G) (f : Rep.coind (⊥ : Subgroup G).subtype B) (x : G) :
    ((Rep.coind (⊥ : Subgroup G).subtype B).ρ h f).1 x = f.1 (x * h) := rfl

private lemma coind_bot_norm_apply (f : Rep.coind (⊥ : Subgroup G).subtype B) (x : G) :
    ((Rep.coind (⊥ : Subgroup G).subtype B).norm.asHom.hom.toLinearMap f).1 x =
      ∑ h : G, f.1 (x * h) := by
  simp only [Rep.norm, Representation.norm]
  simp
  rfl

/-- On the coinduction from `⊥`, the image of the norm map is the kernel of `ρ(g) - 1`. -/
private lemma coind_bot_range_norm (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (Rep.coind (⊥ : Subgroup G).subtype B).norm.asHom.hom.toLinearMap =
      LinearMap.ker
        (Rep.applyAsHom (Rep.coind (⊥ : Subgroup G).subtype B) g - 𝟙 _).hom.toLinearMap := by
  classical
  refine le_antisymm ?_ fun f hf ↦ ?_
  · rintro _ ⟨f, rfl⟩
    have := congrArg (fun φ ↦ φ.hom f) (Rep.FiniteCyclicGroup.normHomCompSub
      (Rep.coind (⊥ : Subgroup G).subtype B) g).zero
    simpa using this
  · have hf' : (Rep.applyAsHom (Rep.coind (⊥ : Subgroup G).subtype B) g).hom f = f := by
      simpa [Rep.sub_hom, sub_eq_zero] using hf
    rw [Rep.applyAsHom_apply] at hf'
    have hinv : f ∈ (Rep.coind (⊥ : Subgroup G).subtype B).ρ.invariants :=
      (Representation.mem_invariants_iff_of_forall_mem_zpowers _ g hg f).2 hf'
    have hc : ∀ x, f.1 x = f.1 1 := fun x ↦ by
      have : ((Rep.coind (⊥ : Subgroup G).subtype B).ρ x f).1 1 = f.1 1 := by rw [hinv x]
      rwa [coind_bot_ρ_apply, one_mul] at this
    refine ⟨⟨(Pi.single (1 : G) (f.1 1) : G → B), mem_coindV_bot B _⟩,
      Subtype.ext (funext fun x ↦ ?_)⟩
    rw [coind_bot_norm_apply, Finset.sum_eq_single x⁻¹ (fun b _ hb ↦ ?_) (by simp), hc x]
    · simp
    · change (Pi.single (1 : G) (f.1 1) : G → B) (x * b) = 0
      rw [Pi.single_apply, ite_eq_right_iff.2]
      intro h
      exact absurd (eq_inv_of_mul_eq_one_right h) hb

/-- On the coinduction from `⊥`, the image of `ρ(g) - 1` is the kernel of the norm map. -/
private lemma coind_bot_range_sub (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range
        (Rep.applyAsHom (Rep.coind (⊥ : Subgroup G).subtype B) g - 𝟙 _).hom.toLinearMap =
      LinearMap.ker (Rep.coind (⊥ : Subgroup G).subtype B).norm.asHom.hom.toLinearMap := by
  classical
  refine le_antisymm ?_ fun f hf ↦ ?_
  · rintro _ ⟨f, rfl⟩
    have := congrArg (fun φ ↦ φ.hom f) (Rep.FiniteCyclicGroup.subCompNormHom
      (Rep.coind (⊥ : Subgroup G).subtype B) g).zero
    simpa using this
  · have hsum : ∑ x : G, f.1 x = 0 := by
      have h0 : ((Rep.coind (⊥ : Subgroup G).subtype B).norm.asHom.hom.toLinearMap f).1 1 =
          0 := by
        rw [LinearMap.mem_ker.1 hf]; rfl
      rw [coind_bot_norm_apply] at h0
      simpa using h0
    have hrange : LinearMap.range
        (Rep.applyAsHom (Rep.coind (⊥ : Subgroup G).subtype B) g - 𝟙 _).hom.toLinearMap =
        LinearMap.range ((Rep.coind (⊥ : Subgroup G).subtype B).ρ g - LinearMap.id) := by
      congr 1
    rw [hrange, ← Representation.FiniteCyclicGroup.coinvariantsKer_eq_range _ g hg]
    let δ : B → Rep.coind (⊥ : Subgroup G).subtype B := fun c ↦
      ⟨(Pi.single (1 : G) c : G → B), mem_coindV_bot B _⟩
    have hf : f = ∑ x : G,
        ((Rep.coind (⊥ : Subgroup G).subtype B).ρ x⁻¹ (δ (f.1 x)) - δ (f.1 x)) := by
      refine Subtype.ext (funext fun y ↦ ?_)
      rw [Submodule.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_sub, Pi.sub_apply, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single y (fun b _ hb ↦ ?_) (by simp)]
      · have : ∑ x : G, (δ (f.1 x)).1 y =
            (Pi.single (1 : G) (∑ x : G, f.1 x) : G → B) y := by
          simp [δ, Pi.single_apply]
        rw [this, hsum, Pi.single_zero, Pi.zero_apply, sub_zero]
        change f.1 y = (Pi.single (1 : G) (f.1 y) : G → B) (y * y⁻¹)
        simp
      · change (Pi.single (1 : G) (f.1 b) : G → B) (y * b⁻¹) = 0
        rw [Pi.single_apply, ite_eq_right_iff.2]
        intro h
        exact absurd (mul_inv_eq_one.1 h).symm hb
    rw [hf]
    exact Submodule.sum_mem _ fun x _ ↦
      Representation.Coinvariants.mem_ker_of_eq x⁻¹ (δ (f.1 x)) _ rfl

end Coind

end CommGroup

/-- **Tate cohomology of a representation coinduced from the trivial subgroup of a finite
cyclic group vanishes.** Let $R$ be a commutative ring, $G$ a finite cyclic group and $B$ a
representation over $R$ of the trivial subgroup of $G$, that is, an $R$-module. Let
$\operatorname{Ind}^G(B)$ be the representation of $G$ coinduced from $B$: the $R$-module of all
functions $f \colon G \to B$, on which $h \in G$ acts by $(h f)(x) = f(xh)$. Then the Tate
cohomology group $\hat H^n(G, \operatorname{Ind}^G(B))$ is zero for every integer $n$.

For a general finite group $G$ this also follows from Shapiro's lemma (Mathlib's for
$|n|$ large, together with the Tate isomorphisms in low degrees); the cyclic case is proved here
directly.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §1, the definition of
$\operatorname{Ind}^G(M_0)$ as the maps $G \to M_0$ before Remark 1.3, and §3, Proposition 3.1
(the Tate cohomology of an induced $G$-module vanishes in every degree, for a finite group $G$
and $R = \mathbb{Z}$). The case of a general commutative ring $R$, and the proof through the
norm map and a generator of $G$, are derived here. -/
theorem isZero_tateCohomology_coind_bot {R G : Type u} [CommRing R] [Group G] [Fintype G]
    [IsCyclic G] (B : Rep.{u} R (⊥ : Subgroup G)) (n : ℤ) :
    IsZero (tateCohomology (Rep.coind (⊥ : Subgroup G).subtype B) n) := by
  let _ : CommGroup G := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact isZero_of_range_eq_ker _ g hg (coind_bot_range_norm B g hg)
    (coind_bot_range_sub B g hg) n

end TateCohomology
