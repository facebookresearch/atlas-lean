/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.Algebra.Homology.FiniteLengthEulerAdditive
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Euler characteristics from singular homology

Lengths of abelian groups are measured as `ℤ`-modules. A family of abelian groups indexed by
`ℕ` has finite length when each group has finite length and the groups vanish in all large
degrees; its Euler characteristic is the alternating sum of the lengths. Applied to singular
homology with coefficients in an abelian group `G`, this gives the Euler characteristic
$\chi_G(X)=\sum_i(-1)^i\,\ell_{\mathbb Z}H_i(X;G)$ of a space and the relative version for a
topological pair. For `G = ℤ/2` the length of an $\mathbb F_2$-vector space is its dimension,
so this is the usual mod-two Euler characteristic.

The long exact sequence of a pair makes the characteristic additive,
$\chi_G(X)=\chi_G(A)+\chi_G(X,A)$, and finiteness of two of the three terms gives finiteness
of the third. Homotopy equivalences preserve finiteness and the characteristic, and the empty
space has characteristic zero.

## Main definitions

* `AlgebraicTopology.GradedFiniteLength`, `AlgebraicTopology.gradedEulerChar`
* `AlgebraicTopology.HasFiniteSingularHomology`, `AlgebraicTopology.singularEulerChar`
* `AlgebraicTopology.HasFiniteRelativeSingularHomology`,
  `AlgebraicTopology.relativeSingularEulerChar`

## Main statements

* `AlgebraicTopology.singularEulerChar_eq_add`: additivity for a pair
* `AlgebraicTopology.singularEulerChar_eq_of_homotopyEquiv`: homotopy invariance

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022): §2.1,
  Corollary 2.11, p. 111, and Theorem 2.16, p. 117 (the long exact sequence of homology
  groups of a short exact sequence of chain complexes); §2.2, "Euler Characteristic",
  Theorem 2.44 and its proof, pp. 146–147, and Exercise 41, p. 159 (field coefficients).
  Page numbers here are those of that edition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject ContinuousMap

universe u

namespace AlgebraicTopology

/-! ## Graded families of abelian groups -/

/-- **Finite-length graded abelian group.** A family $(H_i)_{i\in\mathbb N}$ of abelian groups
has finite length when every $H_i$ has finite length as a $\mathbb Z$-module and there is an
$N$ with $H_i=0$ for all $i\ge N$. -/
def GradedFiniteLength (H : ℕ → AddCommGrpCat.{u}) : Prop :=
  (∀ i, Module.length ℤ (H i) ≠ ⊤) ∧ ∃ N, ∀ i, N ≤ i → IsZero (H i)

/-- **Euler characteristic of a graded abelian group.** For a family $(H_i)_{i\in\mathbb N}$ of
abelian groups this is $\sum_i(-1)^i\,\ell_{\mathbb Z}(H_i)$, a finite sum (`finsum`) of integers,
where a group of infinite length counts as `0`. The value is meaningful when the family has
finite length (`GradedFiniteLength`); otherwise the sum may have infinite support and is `0`. -/
noncomputable def gradedEulerChar (H : ℕ → AddCommGrpCat.{u}) : ℤ :=
  ∑ᶠ i, (-1 : ℤ) ^ i * ((Module.length ℤ (H i)).toNat : ℤ)

/-- A zero abelian group has length zero. -/
theorem length_eq_zero_of_isZero {G : AddCommGrpCat.{u}} (h : IsZero G) :
    Module.length ℤ G = 0 :=
  Module.length_eq_zero_iff.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h)

/-- Isomorphic abelian groups have the same length. -/
theorem length_eq_of_iso {G G' : AddCommGrpCat.{u}} (e : G ≅ G') :
    Module.length ℤ G = Module.length ℤ G' :=
  (AddEquiv.toIntLinearEquiv e.addCommGroupIsoToAddEquiv).length_eq

/-- If $H_i=0$ for all $i\ge N$, then the Euler characteristic of $(H_i)$ is the finite sum
$\sum_{i<N}(-1)^i\,\ell_{\mathbb Z}(H_i)$. -/
theorem gradedEulerChar_eq_sum {H : ℕ → AddCommGrpCat.{u}} {N : ℕ}
    (hN : ∀ i, N ≤ i → IsZero (H i)) :
    gradedEulerChar H =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * ((Module.length ℤ (H i)).toNat : ℤ) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (by simp [length_eq_zero_of_isZero (hN i (not_lt.mp h))])

/-- Degreewise isomorphic graded abelian groups are simultaneously of finite length. -/
theorem gradedFiniteLength_congr {H H' : ℕ → AddCommGrpCat.{u}} (e : ∀ i, H i ≅ H' i) :
    GradedFiniteLength H ↔ GradedFiniteLength H' := by
  constructor
  · rintro ⟨h1, N, hN⟩
    exact ⟨fun i => length_eq_of_iso (e i) ▸ h1 i, N, fun i hi => (hN i hi).of_iso (e i).symm⟩
  · rintro ⟨h1, N, hN⟩
    exact ⟨fun i => (length_eq_of_iso (e i)).symm ▸ h1 i, N, fun i hi => (hN i hi).of_iso (e i)⟩

/-- Degreewise isomorphic graded abelian groups have the same Euler characteristic. -/
theorem gradedEulerChar_congr {H H' : ℕ → AddCommGrpCat.{u}} (e : ∀ i, H i ≅ H' i) :
    gradedEulerChar H = gradedEulerChar H' := by
  simp only [gradedEulerChar, fun i => length_eq_of_iso (e i)]

/-- **A graded group concentrated in one degree.** If $H_i\cong G$ for $i=m$ and $H_i=0$ for
$i\ne m$, where $G$ has finite length, then $(H_i)$ has finite length and Euler characteristic
$(-1)^m\,\ell_{\mathbb Z}(G)$. -/
theorem gradedFiniteLength_of_iso_ite {H : ℕ → AddCommGrpCat.{u}} {G : AddCommGrpCat.{u}}
    {m : ℕ} (e : ∀ i, H i ≅ (if i = m then G else 0)) (hG : Module.length ℤ G ≠ ⊤) :
    GradedFiniteLength H ∧
      gradedEulerChar H = (-1 : ℤ) ^ m * ((Module.length ℤ G).toNat : ℤ) := by
  have hz : ∀ i, i ≠ m → IsZero (H i) := fun i hi =>
    (isZero_zero _).of_iso ((e i).trans (eqToIso (by simp [hi])))
  have hm : Module.length ℤ (H m) = Module.length ℤ G :=
    length_eq_of_iso ((e m).trans (eqToIso (by simp)))
  have hN : ∀ i, m + 1 ≤ i → IsZero (H i) := fun i hi => hz i (by omega)
  refine ⟨⟨fun i => ?_, m + 1, hN⟩, ?_⟩
  · by_cases hi : i = m
    · subst hi
      rw [hm]
      exact hG
    · rw [length_eq_zero_of_isZero (hz i hi)]
      exact ENat.zero_ne_top
  · rw [gradedEulerChar_eq_sum hN, Finset.sum_eq_single m]
    · rw [hm]
    · intro i _ hi
      simp [length_eq_zero_of_isZero (hz i hi)]
    · simp

/-- A graded abelian group that vanishes in every degree has finite length and Euler
characteristic `0`. -/
theorem gradedFiniteLength_of_isZero {H : ℕ → AddCommGrpCat.{u}} (h : ∀ i, IsZero (H i)) :
    GradedFiniteLength H ∧ gradedEulerChar H = 0 := by
  refine ⟨⟨fun i => ?_, 0, fun i _ => h i⟩, ?_⟩
  · rw [length_eq_zero_of_isZero (h i)]
    exact ENat.zero_ne_top
  · rw [gradedEulerChar_eq_sum (N := 0) (fun i _ => h i)]
    simp

/-! ## Short exact sequences of chain complexes -/

section ShortExact

variable {S : ShortComplex (ChainComplex AddCommGrpCat.{u} ℕ)}

private lemma exact_toIntLinearMap {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    Function.Exact f.hom.toIntLinearMap g.hom.toIntLinearMap :=
  (ShortComplex.ab_exact_iff_function_exact _).mp h

private lemma length_le_of_exact {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    Module.length ℤ B ≤ Module.length ℤ A + Module.length ℤ C := by
  rw [Module.length_eq_range_add_range_of_exact ℤ _ _ (exact_toIntLinearMap h)]
  gcongr
  · exact Module.length_le_of_surjective _ f.hom.toIntLinearMap.surjective_rangeRestrict
  · exact Module.length_le_of_injective _ (Submodule.injective_subtype _)

private lemma length_ne_top_of_exact {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (hA : Module.length ℤ A ≠ ⊤)
    (hC : Module.length ℤ C ≠ ⊤) : Module.length ℤ B ≠ ⊤ :=
  ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hA, hC⟩) (length_le_of_exact h)

private lemma isZero_of_exact {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (hA : IsZero A) (hC : IsZero C) :
    IsZero B :=
  h.isZero_of_both_zeros (hA.eq_of_src _ _) (hC.eq_of_tgt _ _)

/-- For a short exact sequence $0\to K_1\to K_2\to K_3\to 0$ of nonnegatively graded chain
complexes of abelian groups, if the homology of $K_1$ and of $K_3$ has finite length, then so
does the homology of $K_2$. -/
theorem gradedFiniteLength_homology_X₂_of_shortExact (hS : S.ShortExact)
    (h₁ : GradedFiniteLength fun i => S.X₁.homology i)
    (h₃ : GradedFiniteLength fun i => S.X₃.homology i) :
    GradedFiniteLength fun i => S.X₂.homology i := by
  obtain ⟨l₁, N₁, z₁⟩ := h₁
  obtain ⟨l₃, N₃, z₃⟩ := h₃
  exact ⟨fun i => length_ne_top_of_exact (hS.homology_exact₂ i) (l₁ i) (l₃ i),
    max N₁ N₃, fun i hi => isZero_of_exact (hS.homology_exact₂ i) (z₁ i (by omega))
      (z₃ i (by omega))⟩

/-- For a short exact sequence $0\to K_1\to K_2\to K_3\to 0$ of nonnegatively graded chain
complexes of abelian groups, if the homology of $K_1$ and of $K_2$ has finite length, then so
does the homology of $K_3$. -/
theorem gradedFiniteLength_homology_X₃_of_shortExact (hS : S.ShortExact)
    (h₁ : GradedFiniteLength fun i => S.X₁.homology i)
    (h₂ : GradedFiniteLength fun i => S.X₂.homology i) :
    GradedFiniteLength fun i => S.X₃.homology i := by
  obtain ⟨l₁, N₁, z₁⟩ := h₁
  obtain ⟨l₂, N₂, z₂⟩ := h₂
  refine ⟨fun i => ?_, max N₂ (N₁ + 1), fun i hi => ?_⟩
  · cases i with
    | zero =>
      have := hS.epi_g
      have : Epi (homologyMap S.g 0) := epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
      exact ne_top_of_le_ne_top (l₂ 0) (Module.length_le_of_surjective
        (homologyMap S.g 0).hom.toIntLinearMap ((AddCommGrpCat.epi_iff_surjective _).mp this))
    | succ j => exact length_ne_top_of_exact (hS.homology_exact₃ (j + 1) j rfl) (l₂ _) (l₁ _)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact isZero_of_exact (hS.homology_exact₃ (j + 1) j rfl) (z₂ _ (by omega)) (z₁ _ (by omega))

/-- For a short exact sequence $0\to K_1\to K_2\to K_3\to 0$ of nonnegatively graded chain
complexes of abelian groups, if the homology of $K_2$ and of $K_3$ has finite length, then so
does the homology of $K_1$. -/
theorem gradedFiniteLength_homology_X₁_of_shortExact (hS : S.ShortExact)
    (h₂ : GradedFiniteLength fun i => S.X₂.homology i)
    (h₃ : GradedFiniteLength fun i => S.X₃.homology i) :
    GradedFiniteLength fun i => S.X₁.homology i := by
  obtain ⟨l₂, N₂, z₂⟩ := h₂
  obtain ⟨l₃, N₃, z₃⟩ := h₃
  exact ⟨fun i => length_ne_top_of_exact (hS.homology_exact₁ (i + 1) i rfl) (l₃ _) (l₂ _),
    max N₂ N₃, fun i hi => isZero_of_exact (hS.homology_exact₁ (i + 1) i rfl) (z₃ _ (by omega))
      (z₂ _ (by omega))⟩

/-- The length of the `ℤ`-module that the inverse of the equivalence
`forget₂ (ModuleCat ℤ) AddCommGrpCat` assigns to an abelian group $A$ is the length of $A$. -/
private theorem length_inverse_forget₂ (A : AddCommGrpCat.{u}) :
    Module.length ℤ ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.obj A) =
      Module.length ℤ A := by
  refine Eq.trans ?_ (length_eq_of_iso
    ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.counitIso.app A))
  congr 1
  exact Subsingleton.elim _ _

/-- The functor from chain complexes of abelian groups to chain complexes of `ℤ`-modules induced
by the inverse of the equivalence `forget₂ (ModuleCat ℤ) AddCommGrpCat`. -/
private noncomputable abbrev toIntModuleComplex :
    ChainComplex AddCommGrpCat.{u} ℕ ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.mapHomologicalComplex _

private noncomputable def homologyToIntModuleComplexIso (K : ChainComplex AddCommGrpCat.{u} ℕ)
    (i : ℕ) : (toIntModuleComplex.obj K).homology i ≅
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.obj (K.homology i) :=
  (K.sc i).mapHomologyIso (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv

private lemma length_homology_toIntModuleComplex (K : ChainComplex AddCommGrpCat.{u} ℕ)
    (i : ℕ) : Module.length ℤ ((toIntModuleComplex.obj K).homology i) =
      Module.length ℤ (K.homology i) := by
  rw [(homologyToIntModuleComplexIso K i).toLinearEquiv.length_eq, length_inverse_forget₂]

private lemma exists_finiteLengthHomologyData (K : ChainComplex AddCommGrpCat.{u} ℕ)
    (h : GradedFiniteLength fun i => K.homology i) :
    ∃ d : FiniteLengthHomologyData ℤ (toIntModuleComplex.obj K),
      finiteLengthEulerCharacteristic ℤ d = gradedEulerChar fun i => K.homology i := by
  obtain ⟨l, N, z⟩ := h
  refine ⟨⟨N, fun j _ => by rw [length_homology_toIntModuleComplex]; exact l j,
    fun j hj => ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv.map_isZero (z j hj)).of_iso
      (homologyToIntModuleComplexIso K j)⟩, ?_⟩
  rw [gradedEulerChar_eq_sum z, finiteLengthEulerCharacteristic]
  simp only [length_homology_toIntModuleComplex]

/-- **Additivity of the Euler characteristic.** For a short exact sequence
$0\to K_1\to K_2\to K_3\to 0$ of nonnegatively graded chain complexes of abelian groups whose
homology has finite length, $\chi(H_*(K_2))=\chi(H_*(K_1))+\chi(H_*(K_3))$. This is
`HomologicalComplex.finiteLengthEulerCharacteristic_shortExact`, transported along the
equivalence between abelian groups and `ℤ`-modules. -/
theorem gradedEulerChar_homology_X₂_of_shortExact (hS : S.ShortExact)
    (h₁ : GradedFiniteLength fun i => S.X₁.homology i)
    (h₂ : GradedFiniteLength fun i => S.X₂.homology i)
    (h₃ : GradedFiniteLength fun i => S.X₃.homology i) :
    gradedEulerChar (fun i => S.X₂.homology i) =
      gradedEulerChar (fun i => S.X₁.homology i) +
        gradedEulerChar (fun i => S.X₃.homology i) := by
  obtain ⟨d₁, e₁⟩ := exists_finiteLengthHomologyData S.X₁ h₁
  obtain ⟨d₂, e₂⟩ := exists_finiteLengthHomologyData S.X₂ h₂
  obtain ⟨d₃, e₃⟩ := exists_finiteLengthHomologyData S.X₃ h₃
  rw [← e₁, ← e₂, ← e₃]
  exact finiteLengthEulerCharacteristic_shortExact (S.map toIntModuleComplex)
    (hS.map_of_exact toIntModuleComplex) d₁ d₂ d₃

end ShortExact

/-! ## Spaces and pairs -/

section Topology

variable (G : AddCommGrpCat.{u})

/-- **Spaces with finite singular homology.** A space $X$ has finite singular homology with
coefficients in the abelian group $G$ when every $H_i(X;G)$ has finite length as an abelian
group and $H_i(X;G)=0$ for all sufficiently large $i$. -/
def HasFiniteSingularHomology (X : TopCat.{u}) : Prop :=
  GradedFiniteLength fun i => ((singularHomologyFunctor AddCommGrpCat.{u} i).obj G).obj X

/-- **Singular Euler characteristic.** For a space $X$ and an abelian group $G$,
$\chi_G(X)=\sum_i(-1)^i\,\ell_{\mathbb Z}H_i(X;G)$, the Euler characteristic
(`gradedEulerChar`) of singular homology with coefficients in $G$. It is meaningful when $X$
has finite singular homology (`HasFiniteSingularHomology`). -/
noncomputable def singularEulerChar (X : TopCat.{u}) : ℤ :=
  gradedEulerChar fun i => ((singularHomologyFunctor AddCommGrpCat.{u} i).obj G).obj X

/-- **Pairs with finite relative singular homology.** A topological pair $(X,A)$ has finite
relative singular homology with coefficients in $G$ when every $H_i(X,A;G)$ has finite length
and $H_i(X,A;G)=0$ for all sufficiently large $i$. -/
def HasFiniteRelativeSingularHomology (P : TopPair.{u}) : Prop :=
  GradedFiniteLength fun i => (relativeSingularHomologyFunctor AddCommGrpCat.{u} G i).obj P

/-- **Relative singular Euler characteristic.** For a topological pair $(X,A)$ and an abelian
group $G$, $\chi_G(X,A)=\sum_i(-1)^i\,\ell_{\mathbb Z}H_i(X,A;G)$, the Euler characteristic
(`gradedEulerChar`) of relative singular homology with coefficients in $G$. -/
noncomputable def relativeSingularEulerChar (P : TopPair.{u}) : ℤ :=
  gradedEulerChar fun i => (relativeSingularHomologyFunctor AddCommGrpCat.{u} G i).obj P

private lemma pairSES_shortExact (P : TopPair.{u}) :
    ((singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P).ShortExact :=
  singularPairShortComplex_shortExact AddCommGrpCat.{u} G P

/-- **Finiteness from the subspace and the pair.** For a topological pair $(X,A)$, if $A$ and
$(X,A)$ have finite singular homology with coefficients in $G$, then so does $X$. -/
theorem HasFiniteSingularHomology.of_snd_of_pair {P : TopPair.{u}}
    (hA : HasFiniteSingularHomology G P.snd) (hP : HasFiniteRelativeSingularHomology G P) :
    HasFiniteSingularHomology G P.fst :=
  gradedFiniteLength_homology_X₂_of_shortExact
    (S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P)
    (pairSES_shortExact G P) hA hP

/-- **Finiteness of the pair.** For a topological pair $(X,A)$, if $X$ and $A$ have finite
singular homology with coefficients in $G$, then so does the pair $(X,A)$. -/
theorem HasFiniteRelativeSingularHomology.of_fst_of_snd {P : TopPair.{u}}
    (hA : HasFiniteSingularHomology G P.snd) (hX : HasFiniteSingularHomology G P.fst) :
    HasFiniteRelativeSingularHomology G P :=
  gradedFiniteLength_homology_X₃_of_shortExact
    (S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P)
    (pairSES_shortExact G P) hA hX

/-- **Finiteness of the subspace.** For a topological pair $(X,A)$, if $X$ and $(X,A)$ have
finite singular homology with coefficients in $G$, then so does $A$. -/
theorem HasFiniteSingularHomology.snd_of_fst_of_pair {P : TopPair.{u}}
    (hX : HasFiniteSingularHomology G P.fst) (hP : HasFiniteRelativeSingularHomology G P) :
    HasFiniteSingularHomology G P.snd :=
  gradedFiniteLength_homology_X₁_of_shortExact
    (S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P)
    (pairSES_shortExact G P) hX hP

/-- **Additivity of the singular Euler characteristic.** For a topological pair $(X,A)$ such
that $A$ and $(X,A)$ have finite singular homology with coefficients in $G$,
$\chi_G(X)=\chi_G(A)+\chi_G(X,A)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Theorem 2.44, pp. 146–147 (additivity of ranks along exact
sequences), applied to the long exact sequence of §2.1, Theorem 2.16, p. 117. -/
theorem singularEulerChar_eq_add {P : TopPair.{u}} (hA : HasFiniteSingularHomology G P.snd)
    (hP : HasFiniteRelativeSingularHomology G P) :
    singularEulerChar G P.fst = singularEulerChar G P.snd + relativeSingularEulerChar G P :=
  gradedEulerChar_homology_X₂_of_shortExact
    (S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P)
    (pairSES_shortExact G P) hA
    (HasFiniteSingularHomology.of_snd_of_pair G hA hP) hP

/-- **Additivity for a subspace.** For a space $X$ and a subset $A\subseteq X$ such that $A$
and $(X,A)$ have finite singular homology with coefficients in $G$, the space $X$ has finite
singular homology and $\chi_G(X)=\chi_G(A)+\chi_G(X,A)$. -/
theorem singularEulerChar_eq_add_of_subset {X : TopCat.{u}} (A : Set X)
    (hA : HasFiniteSingularHomology G (TopCat.of A))
    (hP : HasFiniteRelativeSingularHomology G (TopPair.ofSubset A)) :
    HasFiniteSingularHomology G X ∧
      singularEulerChar G X =
        singularEulerChar G (TopCat.of A) + relativeSingularEulerChar G (TopPair.ofSubset A) :=
  ⟨HasFiniteSingularHomology.of_snd_of_pair G (P := TopPair.ofSubset A) hA hP,
    singularEulerChar_eq_add G (P := TopPair.ofSubset A) hA hP⟩

/-- **Finiteness of a subspace pair.** For a space $X$ and a subset $A\subseteq X$ such that
$X$ and $A$ have finite singular homology with coefficients in $G$, the pair $(X,A)$ has finite
relative singular homology and $\chi_G(X)=\chi_G(A)+\chi_G(X,A)$. -/
theorem hasFiniteRelativeSingularHomology_of_subset_and_eq_add {X : TopCat.{u}} (A : Set X)
    (hX : HasFiniteSingularHomology G X) (hA : HasFiniteSingularHomology G (TopCat.of A)) :
    HasFiniteRelativeSingularHomology G (TopPair.ofSubset A) ∧
      singularEulerChar G X =
        singularEulerChar G (TopCat.of A) + relativeSingularEulerChar G (TopPair.ofSubset A) := by
  have hP := HasFiniteRelativeSingularHomology.of_fst_of_snd G (P := TopPair.ofSubset A) hA hX
  exact ⟨hP, singularEulerChar_eq_add G (P := TopPair.ofSubset A) hA hP⟩

/-- **Finiteness of a subspace.** For a space $X$ and a subset $A\subseteq X$ such that $X$
and the pair $(X,A)$ have finite singular homology with coefficients in $G$, the subspace $A$
has finite singular homology and $\chi_G(X)=\chi_G(A)+\chi_G(X,A)$. -/
theorem singularEulerChar_subset_of_pair {X : TopCat.{u}} (A : Set X)
    (hX : HasFiniteSingularHomology G X)
    (hP : HasFiniteRelativeSingularHomology G (TopPair.ofSubset A)) :
    HasFiniteSingularHomology G (TopCat.of A) ∧
      singularEulerChar G X =
        singularEulerChar G (TopCat.of A) + relativeSingularEulerChar G (TopPair.ofSubset A) := by
  have hA := HasFiniteSingularHomology.snd_of_fst_of_pair G (P := TopPair.ofSubset A) hX hP
  exact ⟨hA, singularEulerChar_eq_add G (P := TopPair.ofSubset A) hA hP⟩

/-- **Invariance under isomorphisms of pairs.** Isomorphic topological pairs are
simultaneously of finite relative singular homology with coefficients in $G$. -/
theorem hasFiniteRelativeSingularHomology_congr {P Q : TopPair.{u}} (e : P ≅ Q) :
    HasFiniteRelativeSingularHomology G P ↔ HasFiniteRelativeSingularHomology G Q :=
  gradedFiniteLength_congr fun i => (relativeSingularHomologyFunctor AddCommGrpCat.{u} G i).mapIso e

/-- **Invariance under isomorphisms of pairs.** Isomorphic topological pairs have the same
relative singular Euler characteristic with coefficients in $G$. -/
theorem relativeSingularEulerChar_congr {P Q : TopPair.{u}} (e : P ≅ Q) :
    relativeSingularEulerChar G P = relativeSingularEulerChar G Q :=
  gradedEulerChar_congr fun i => (relativeSingularHomologyFunctor AddCommGrpCat.{u} G i).mapIso e

/-- The singular homology groups of homotopy equivalent spaces are isomorphic in every
degree, through the maps induced by the homotopy equivalence. -/
noncomputable def singularHomologyIsoOfHomotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) (i : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat.{u} i).obj G).obj (TopCat.of X) ≅
      ((singularHomologyFunctor AddCommGrpCat.{u} i).obj G).obj (TopCat.of Y) :=
  singularHomologyMapIso AddCommGrpCat.{u} i (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)
    e.left_inv.some e.right_inv.some G

/-- **Homotopy invariance of finiteness.** Homotopy equivalent spaces $X\simeq Y$ are
simultaneously of finite singular homology with coefficients in $G$. -/
theorem hasFiniteSingularHomology_iff_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) :
    HasFiniteSingularHomology G (TopCat.of X) ↔ HasFiniteSingularHomology G (TopCat.of Y) :=
  gradedFiniteLength_congr (singularHomologyIsoOfHomotopyEquiv G e)

/-- **Homotopy invariance of the Euler characteristic.** Homotopy equivalent spaces $X\simeq Y$
satisfy $\chi_G(X)=\chi_G(Y)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.11, p. 111 (homotopy equivalences induce isomorphisms on
homology). -/
theorem singularEulerChar_eq_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) :
    singularEulerChar G (TopCat.of X) = singularEulerChar G (TopCat.of Y) :=
  gradedEulerChar_congr (singularHomologyIsoOfHomotopyEquiv G e)

/-- **Topological invariance of finiteness.** Homeomorphic spaces are simultaneously of finite
singular homology with coefficients in $G$. -/
theorem hasFiniteSingularHomology_iff_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasFiniteSingularHomology G (TopCat.of X) ↔ HasFiniteSingularHomology G (TopCat.of Y) :=
  hasFiniteSingularHomology_iff_of_homotopyEquiv G e.toHomotopyEquiv

/-- **Topological invariance of the Euler characteristic.** Homeomorphic spaces $X\cong Y$
satisfy $\chi_G(X)=\chi_G(Y)$. -/
theorem singularEulerChar_eq_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    singularEulerChar G (TopCat.of X) = singularEulerChar G (TopCat.of Y) :=
  singularEulerChar_eq_of_homotopyEquiv G e.toHomotopyEquiv

/-- Every singular homology group of an empty space is zero. -/
theorem isZero_singularHomology_of_isEmpty (X : TopCat.{u}) [IsEmpty X] (i : ℕ) :
    IsZero (((singularHomologyFunctor AddCommGrpCat.{u} i).obj G).obj X) :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) i).map_isZero
    (isZero_singularChainFunctor_of_isEmpty AddCommGrpCat.{u} G X)

/-- **The empty space.** An empty space has finite singular homology with coefficients in $G$
and Euler characteristic $0$. -/
theorem hasFiniteSingularHomology_of_isEmpty (X : TopCat.{u}) [IsEmpty X] :
    HasFiniteSingularHomology G X ∧ singularEulerChar G X = 0 :=
  gradedFiniteLength_of_isZero (isZero_singularHomology_of_isEmpty G X)

/-- **Pairs with empty subspace.** If $A=\varnothing$, the pair $(X,A)$ has finite relative
singular homology with coefficients in $G$ exactly when $X$ has finite singular homology, and
then $\chi_G(X,A)=\chi_G(X)$. -/
theorem relativeSingularEulerChar_of_isEmpty_snd (P : TopPair.{u}) [IsEmpty P.snd] :
    (HasFiniteRelativeSingularHomology G P ↔ HasFiniteSingularHomology G P.fst) ∧
      relativeSingularEulerChar G P = singularEulerChar G P.fst :=
  ⟨gradedFiniteLength_congr fun i => (singularHomologyEmptyPairObjIso AddCommGrpCat.{u} G P i).symm,
    gradedEulerChar_congr fun i => (singularHomologyEmptyPairObjIso AddCommGrpCat.{u} G P i).symm⟩

end Topology

/-! ## Coefficients in `ℤ/2` -/

/-- The cyclic group of order two has length one as a $\mathbb Z$-module: it is a simple
module, since a group of prime order has no proper nontrivial subgroups. -/
theorem length_zmod_two : Module.length ℤ (ZMod 2) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  have : Fact (Nat.card (ZMod 2)).Prime := ⟨by simpa using Nat.prime_two⟩
  rcases N.toAddSubgroup.eq_bot_or_eq_top_of_prime_card with h | h
  · exact Or.inl (Submodule.toAddSubgroup_injective h)
  · exact Or.inr (Submodule.toAddSubgroup_injective h)

end AlgebraicTopology
