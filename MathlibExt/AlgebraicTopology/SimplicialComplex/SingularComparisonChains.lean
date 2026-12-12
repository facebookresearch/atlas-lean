/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.LinkChains
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Homology.QuasiIso
public import MathlibExt.Algebra.Category.ModuleCat.FinrankHomology

/-!
# Rational simplicial chain complexes of finite families of faces

For a finite family `T` of finite subsets of `ℕ` that is closed under intervals (a member of `T`
lying between two members of `T` belongs to `T`), the boundary matrices of
`MathlibExt.Combinatorics.RationalSimplicialHomologyShared.boundaryMatrix` compose to zero
(`RationalSimplicialHomologyShared.boundaryMatrix_mul_boundaryMatrix_eq_zero`), so they form a
chain complex of finite-dimensional rational vector spaces `simplicialChainComplex T`, with the
members of `T` having `n + 1` elements as a basis in degree `n`. Families of the form `K \ K₀`,
for a simplicial complex `K` and a subcomplex `K₀`, are closed under intervals; their chain
complexes are the relative simplicial chain complexes.

* `finrank_homology_simplicialChainComplex`: when `∅ ∉ T`, the homology in degree `n` has dimension
  `reducedBetti T (n + 1)`.
* `simplicial_shortExact`: a subfamily `T₁` closed downward in `T` gives a short exact sequence
  `0 → C(T₁) → C(T) → C(T \ T₁) → 0`.
* `reducedBetti_eq_zero_of_isConeWithApex`: a cone over a smallest apex has vanishing reduced Betti
  numbers (an explicit contracting homotopy).
-/

@[expose] public section

open Finset CategoryTheory Limits MathlibExt.Combinatorics.RationalSimplicialHomologyShared

namespace MathlibExt.AlgebraicTopology.SimplicialComplex

/-- **Boundary coefficient.** For finite sets $\tau, \sigma \subseteq \mathbb{N}$, the boundary
coefficient of $\tau$ in $\sigma$ is
$\sum_{v \in \sigma} [\sigma \setminus \{v\} = \tau]\,(-1)^{\#\{w \in \sigma \mid w < v\}}$: it is
$(-1)^i$ when $\tau$ is $\sigma$ with its $i$-th smallest element removed, and $0$ otherwise. -/
def bdryCoeff (τ σ : Finset ℕ) : ℚ :=
  ∑ v ∈ σ, if σ.erase v = τ then (-1) ^ (σ.filter (· < v)).card else 0

/-- The entries of a boundary matrix are boundary coefficients. -/
theorem boundaryMatrix_apply (K : Finset (Finset ℕ)) (k : ℕ) (τ σ) :
    boundaryMatrix K k τ σ = bdryCoeff τ.1 σ.1 :=
  rfl

/-- The boundary coefficient of $\rho$ in $\tau$ vanishes unless $\rho \subseteq \tau$. -/
theorem bdryCoeff_eq_zero_of_not_subset {ρ τ : Finset ℕ} (h : ¬ ρ ⊆ τ) : bdryCoeff ρ τ = 0 := by
  refine sum_eq_zero fun u _ => ?_
  rw [ite_eq_right_iff]
  rintro rfl
  exact absurd (erase_subset u τ) h

/-- **Rational simplicial chain complex of a family of faces.** For an interval-closed finite family
$T$ of finite subsets of $\mathbb{N}$, the chain complex of rational vector spaces whose degree-$n$
term is $\mathbb{Q}^{T_{n+1}}$, for $T_{n+1}$ the members of $T$ with $n + 1$ elements, and whose
differential from degree $n + 1$ to degree $n$ is the boundary matrix $\partial_{n+1}$ of $T$. -/
noncomputable def simplicialChainComplex (T : Finset (Finset ℕ)) (hT : IsIntervalClosedFamily T) :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (facesOfCard T (n + 1) → ℚ))
    (fun n => ModuleCat.ofHom (Matrix.toLin' (boundaryMatrix T (n + 1))))
    (fun n => by
      ext1
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
      rw [← Matrix.toLin'_mul, boundaryMatrix_mul_boundaryMatrix_eq_zero hT, map_zero])

section Homology

variable {T : Finset (Finset ℕ)} (hT : IsIntervalClosedFamily T)

/-- The degree-$n$ term of the simplicial chain complex is $\mathbb{Q}^{T_{n+1}}$. -/
theorem simplicialChainComplex_X (n : ℕ) :
    (simplicialChainComplex T hT).X n = ModuleCat.of ℚ (facesOfCard T (n + 1) → ℚ) :=
  rfl

/-- The differential of the simplicial chain complex from degree $n + 1$ to degree $n$ is the
boundary matrix $\partial_{n+1}$. -/
theorem simplicialChainComplex_d (n : ℕ) :
    (simplicialChainComplex T hT).d (n + 1) n =
      ModuleCat.ofHom (Matrix.toLin' (boundaryMatrix T (n + 1))) := by
  simp [simplicialChainComplex]

/-- The terms of the simplicial chain complex are finite-dimensional. -/
instance (n : ℕ) : FiniteDimensional ℚ ((simplicialChainComplex T hT).X n) := by
  rw [simplicialChainComplex_X]
  infer_instance

/-- The image of the differential from degree $n + 1$ has dimension
$\operatorname{rank} \partial_{n+1}$. -/
theorem finrank_range_simplicialChainComplex_d (n : ℕ) :
    Module.finrank ℚ (LinearMap.range ((simplicialChainComplex T hT).d (n + 1) n).hom) =
      (boundaryMatrix T (n + 1)).rank := by
  rw [simplicialChainComplex_d]
  rfl

/-- The kernel of the differential from degree $n + 1$ has dimension
$\#T_{n+2} - \operatorname{rank} \partial_{n+1}$. -/
theorem finrank_ker_simplicialChainComplex_d (n : ℕ) :
    (Module.finrank ℚ (LinearMap.ker ((simplicialChainComplex T hT).d (n + 1) n).hom) : ℤ) =
      (facesOfCard T (n + 1 + 1)).card - (boundaryMatrix T (n + 1)).rank := by
  rw [simplicialChainComplex_d]
  have := Matrix.finrank_ker_toLin' (boundaryMatrix T (n + 1))
  rwa [Fintype.card_coe] at this

/-- **Homology of the simplicial chain complex.** For an interval-closed finite family $T$ of
finite subsets of $\mathbb{N}$ with $\emptyset \notin T$ and $n \in \mathbb{N}$, the homology
of `simplicialChainComplex T` in degree $n$ has dimension `reducedBetti T (n + 1)` over
$\mathbb{Q}$. -/
theorem finrank_homology_simplicialChainComplex (h0 : ∅ ∉ T) (n : ℕ) :
    (Module.finrank ℚ ((simplicialChainComplex T hT).homology n) : ℤ) =
      reducedBetti T (n + 1) := by
  have hr0 : (boundaryMatrix T (0 + 1)).rank = (boundaryMatrix T 1).rank := rfl
  rcases n with _ | n
  · have e := ((simplicialChainComplex T hT).homologyIsoSc' 1 0 0 (by simp)
      (by simp)).toLinearEquiv
    have : FiniteDimensional ℚ ((simplicialChainComplex T hT).sc' 1 0 0).X₂ :=
      inferInstanceAs (FiniteDimensional ℚ ((simplicialChainComplex T hT).X 0))
    have key := ShortComplex.finrank_homology_add_finrank_range ((simplicialChainComplex T hT).sc'
        1 0 0)
    rw [← e.finrank_eq] at key
    change _ + Module.finrank ℚ (LinearMap.range ((simplicialChainComplex T hT).d 1 0).hom) =
      Module.finrank ℚ (LinearMap.ker ((simplicialChainComplex T hT).d 0 0).hom) at key
    rw [finrank_range_simplicialChainComplex_d, (simplicialChainComplex T hT).shape 0 0 (by simp),
      ModuleCat.hom_zero, LinearMap.ker_zero, finrank_top] at key
    have h00 : (boundaryMatrix T 0).rank = 0 := by
      have : IsEmpty (facesOfCard T 0) := by
        rw [isEmpty_subtype]
        intro G hG
        simp only [facesOfCard, mem_filter, card_eq_zero] at hG
        exact h0 (hG.2 ▸ hG.1)
      exact le_antisymm ((Matrix.rank_le_card_height _).trans (by simp)) (Nat.zero_le _)
    have hX : Module.finrank ℚ ((simplicialChainComplex T hT).X 0) = (facesOfCard T 1).card := by
      rw [simplicialChainComplex_X]
      simp
    rw [reducedBetti, ite_eq_right (by omega), h00]
    have : Module.finrank ℚ ((simplicialChainComplex T hT).sc' 1 0 0).X₂ =
        (facesOfCard T 1).card := hX
    push_cast
    omega
  · have e := ((simplicialChainComplex T hT).homologyIsoSc' (n + 2) (n + 1) n (by simp)
      (by simp)).toLinearEquiv
    have : FiniteDimensional ℚ ((simplicialChainComplex T hT).sc' (n + 2) (n + 1) n).X₂ :=
      inferInstanceAs (FiniteDimensional ℚ ((simplicialChainComplex T hT).X (n + 1)))
    have key := ShortComplex.finrank_homology_add_finrank_range
      ((simplicialChainComplex T hT).sc' (n + 2) (n + 1) n)
    rw [← e.finrank_eq] at key
    change _ + Module.finrank ℚ
        (LinearMap.range ((simplicialChainComplex T hT).d (n + 1 + 1) (n + 1)).hom) =
      Module.finrank ℚ (LinearMap.ker ((simplicialChainComplex T hT).d (n + 1) n).hom) at key
    rw [finrank_range_simplicialChainComplex_d] at key
    have hk := finrank_ker_simplicialChainComplex_d hT n
    rw [reducedBetti, ite_eq_right (by omega), Nat.add_sub_cancel]
    omega

end Homology

section ShortExact

/-- The inclusion of the members of $T_1$ with $k$ elements among the members of $T$ with $k$
elements, for $T_1 \subseteq T$. -/
def facesOfCardMap {T₁ T : Finset (Finset ℕ)} (h : T₁ ⊆ T) (k : ℕ) :
    facesOfCard T₁ k → facesOfCard T k :=
  fun τ => ⟨τ.1, mem_filter.2 ⟨h (mem_filter.1 τ.2).1, (mem_filter.1 τ.2).2⟩⟩

/-- The inclusion of the $k$-element members of a subfamily is injective. -/
theorem facesOfCardMap_injective {T₁ T : Finset (Finset ℕ)} (h : T₁ ⊆ T) (k : ℕ) :
    Function.Injective (facesOfCardMap h k) :=
  fun _ _ e => Subtype.ext (by simpa [facesOfCardMap] using congrArg Subtype.val e)

open Classical in
/-- **Extension by zero.** For finite families $T_1, T$ of finite subsets of $\mathbb{N}$, the
linear map $\mathbb{Q}^{(T_1)_k} \to \mathbb{Q}^{T_k}$ sending $x$ to the function equal to $x$
on the members of $T$ that lie in $T_1$ and to $0$ elsewhere. -/
noncomputable def extendByZero {T₁ T : Finset (Finset ℕ)} (k : ℕ) :
    (facesOfCard T₁ k → ℚ) →ₗ[ℚ] (facesOfCard T k → ℚ) where
  toFun x τ := if h : τ.1 ∈ T₁ then x ⟨τ.1, mem_filter.2 ⟨h, (mem_filter.1 τ.2).2⟩⟩ else 0
  map_add' x y := by
    ext τ
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext τ
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

open Classical in
/-- Extension by zero evaluated at a member: the value at that member if it lies in the subfamily,
and $0$ otherwise. -/
theorem extendByZero_apply {T₁ T : Finset (Finset ℕ)} (k : ℕ) (x : facesOfCard T₁ k → ℚ)
    (τ : facesOfCard T k) :
    extendByZero k x τ =
      if h : τ.1 ∈ T₁ then x ⟨τ.1, mem_filter.2 ⟨h, (mem_filter.1 τ.2).2⟩⟩ else 0 :=
  rfl

/-- **Lower subfamilies.** A subfamily $T_1 \subseteq T$ is lower in $T$ when every member of $T$
contained in a member of $T_1$ belongs to $T_1$. -/
def IsLowerIn (T₁ T : Finset (Finset ℕ)) : Prop :=
  T₁ ⊆ T ∧ ∀ σ ∈ T₁, ∀ τ ∈ T, τ ⊆ σ → τ ∈ T₁

/-- A lower subfamily of an interval-closed family is interval-closed. -/
theorem IsLowerIn.isIntervalClosedFamily {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    (hT : IsIntervalClosedFamily T) : IsIntervalClosedFamily T₁ :=
  fun ρ hρ σ hσ τ h1 h2 => h.2 σ hσ τ (hT ρ (h.1 hρ) σ (h.1 hσ) τ h1 h2) h2

/-- The complement of a lower subfamily in an interval-closed family is interval-closed. -/
theorem IsLowerIn.isIntervalClosedFamily_sdiff {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    (hT : IsIntervalClosedFamily T) : IsIntervalClosedFamily (T \ T₁) := by
  intro ρ hρ σ hσ τ h1 h2
  rw [mem_sdiff] at hρ hσ ⊢
  exact ⟨hT ρ hρ.1 σ hσ.1 τ h1 h2, fun hτ1 => hρ.2 (h.2 τ hτ1 ρ hρ.1 h1)⟩

/-- For $T_1$ lower in $T$, $\rho \in T \setminus T_1$ and $\sigma \in T_1$, the boundary
coefficient of $\rho$ in $\sigma$ vanishes. -/
theorem bdryCoeff_eq_zero_of_isLowerIn {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    {ρ σ : Finset ℕ} (hρ : ρ ∈ T) (hρ₁ : ρ ∉ T₁) (hσ : σ ∈ T₁) : bdryCoeff ρ σ = 0 := by
  by_contra hne
  by_cases hsub : ρ ⊆ σ
  · exact hρ₁ (h.2 σ hσ ρ hρ hsub)
  · exact hne (bdryCoeff_eq_zero_of_not_subset hsub)

/-- Extension by zero from a lower subfamily commutes with the boundary matrices. -/
theorem toLin'_boundaryMatrix_extendByZero {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    (k : ℕ) (x : facesOfCard T₁ (k + 1) → ℚ) :
    Matrix.toLin' (boundaryMatrix T k) (extendByZero (k + 1) x) =
      extendByZero k (Matrix.toLin' (boundaryMatrix T₁ k) x) := by
  classical
  ext ρ
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, boundaryMatrix_apply,
    extendByZero_apply]
  rw [← Fintype.sum_of_injective (facesOfCardMap h.1 (k + 1))
    (facesOfCardMap_injective h.1 (k + 1)) (fun σ => bdryCoeff ρ.1 σ.1 * x σ)]
  · split_ifs with hρ
    · rfl
    · exact sum_eq_zero fun σ _ => by
        rw [bdryCoeff_eq_zero_of_isLowerIn h (mem_filter.1 ρ.2).1 hρ (mem_filter.1 σ.2).1,
          zero_mul]
  · intro σ hσ
    rw [dite_eq_right_iff.2, mul_zero]
    intro hσ₁
    exact absurd ⟨⟨σ.1, mem_filter.2 ⟨hσ₁, (mem_filter.1 σ.2).2⟩⟩, rfl⟩ hσ
  · intro σ
    simp only [facesOfCardMap]
    have hh : σ.1 ∈ T₁ := (mem_filter.1 σ.2).1
    simp [hh]

/-- Restriction to the complement of a lower subfamily commutes with the boundary matrices. -/
theorem toLin'_boundaryMatrix_funLeft {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    (k : ℕ) (x : facesOfCard T (k + 1) → ℚ) :
    Matrix.toLin' (boundaryMatrix (T \ T₁) k) (x ∘ facesOfCardMap sdiff_subset (k + 1)) =
      (Matrix.toLin' (boundaryMatrix T k) x) ∘ facesOfCardMap sdiff_subset k := by
  classical
  ext ρ
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, boundaryMatrix_apply,
    Function.comp_apply]
  refine Fintype.sum_of_injective (facesOfCardMap sdiff_subset (k + 1))
    (facesOfCardMap_injective _ (k + 1)) _ _ ?_ (fun σ => rfl)
  intro σ hσ
  have hσ₁ : σ.1 ∈ T₁ := by
    by_contra hn
    exact hσ ⟨⟨σ.1, mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_filter.1 σ.2).1, hn⟩,
      (mem_filter.1 σ.2).2⟩⟩, rfl⟩
  have hρ := mem_sdiff.1 (mem_filter.1 ρ.2).1
  rw [show (facesOfCardMap sdiff_subset k ρ).1 = ρ.1 from rfl,
    bdryCoeff_eq_zero_of_isLowerIn h hρ.1 hρ.2 hσ₁, zero_mul]

/-- **Inclusion of a lower subfamily.** For $T_1$ lower in an interval-closed family $T$, the chain
map $C(T_1) \to C(T)$ extending chains by zero. -/
noncomputable def simplicialInclusion {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    (hT : IsIntervalClosedFamily T) :
    simplicialChainComplex T₁ (h.isIntervalClosedFamily hT) ⟶ simplicialChainComplex T hT :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (extendByZero (n + 1))) fun n => by
    rw [simplicialChainComplex_d, simplicialChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => toLin'_boundaryMatrix_extendByZero h (n + 1) x)

/-- **Projection onto the complement.** For $T_1$ lower in an interval-closed family $T$, the chain
map $C(T) \to C(T \setminus T_1)$ restricting chains to the members of $T \setminus T_1$. -/
noncomputable def simplicialProjection {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    (hT : IsIntervalClosedFamily T) :
    simplicialChainComplex T hT ⟶
      simplicialChainComplex (T \ T₁) (h.isIntervalClosedFamily_sdiff hT) :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (facesOfCardMap sdiff_subset (n + 1))))
    fun n => by
      rw [simplicialChainComplex_d, simplicialChainComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => toLin'_boundaryMatrix_funLeft h (n + 1) x)

/-- Extending by zero and then restricting to the complement gives zero. -/
theorem extendByZero_comp_funLeft {T₁ T : Finset (Finset ℕ)} (k : ℕ)
    (x : facesOfCard T₁ k → ℚ) :
    (extendByZero (T := T) k x) ∘ facesOfCardMap (sdiff_subset (s := T) (t := T₁)) k = 0 := by
  classical
  funext τ
  simp only [Function.comp_apply, extendByZero_apply, facesOfCardMap, Pi.zero_apply]
  rw [dite_eq_right_iff]
  intro hτ
  exact absurd hτ (mem_sdiff.1 (mem_filter.1 τ.2).1).2

/-- Extending by zero and then evaluating at a member of the subfamily returns the value. -/
theorem extendByZero_apply_facesOfCardMap {T₁ T : Finset (Finset ℕ)} (h : T₁ ⊆ T) (k : ℕ)
    (x : facesOfCard T₁ k → ℚ) (τ : facesOfCard T₁ k) :
    extendByZero (T := T) k x (facesOfCardMap h k τ) = x τ := by
  classical
  simp only [extendByZero_apply, facesOfCardMap]
  have hh : τ.1 ∈ T₁ := (mem_filter.1 τ.2).1
  simp [hh]

/-- Extension by zero from a subfamily $T_1 \subseteq T$ is injective. -/
theorem extendByZero_injective {T₁ T : Finset (Finset ℕ)} (h : T₁ ⊆ T) (k : ℕ) :
    Function.Injective (extendByZero (T₁ := T₁) (T := T) k) := by
  intro x y hxy
  funext τ
  have := congrFun hxy (facesOfCardMap h k τ)
  rwa [extendByZero_apply_facesOfCardMap, extendByZero_apply_facesOfCardMap] at this

/-- The inclusion followed by the projection is zero. -/
theorem simplicialInclusion_comp_simplicialProjection {T₁ T : Finset (Finset ℕ)}
    (h : IsLowerIn T₁ T) (hT : IsIntervalClosedFamily T) :
    simplicialInclusion h hT ≫ simplicialProjection h hT = 0 := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => extendByZero_comp_funLeft (n + 1) x)

/-- **Short exact sequence of a lower subfamily.** For $T_1$ lower in an interval-closed family
$T$, the sequence $0 \to C(T_1) \to C(T) \to C(T \setminus T_1) \to 0$ of simplicial chain
complexes, given by `simplicialInclusion` and `simplicialProjection`, is short exact. -/
theorem simplicial_shortExact {T₁ T : Finset (Finset ℕ)} (h : IsLowerIn T₁ T)
    (hT : IsIntervalClosedFamily T) :
    (ShortComplex.mk _ _ (simplicialInclusion_comp_simplicialProjection h hT)).ShortExact := by
  classical
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro x
    constructor
    · intro hx
      refine ⟨x ∘ facesOfCardMap h.1 (n + 1), ?_⟩
      change extendByZero (n + 1) (x ∘ facesOfCardMap h.1 (n + 1)) = x
      funext τ
      rw [extendByZero_apply]
      split_ifs with hτ
      · rfl
      · have := congrFun hx ⟨τ.1, mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_filter.1 τ.2).1, hτ⟩,
          (mem_filter.1 τ.2).2⟩⟩
        exact this.symm
    · rintro ⟨y, rfl⟩
      exact extendByZero_comp_funLeft (n + 1) y
  · exact extendByZero_injective h.1 (n + 1)
  · intro y
    refine ⟨extendByZero (n + 1) y, ?_⟩
    funext τ
    exact extendByZero_apply_facesOfCardMap sdiff_subset (n + 1) y τ

end ShortExact

section Cone

/-- **Cones with a smallest apex.** A family $T$ of finite subsets of $\mathbb{N}$ is a cone with
apex $v$ when adding $v$ to a member not containing it, or removing $v$ from a member containing
it, gives a member, and $v$ is smaller than every other element of every member. -/
structure IsConeWithApex (T : Finset (Finset ℕ)) (v : ℕ) : Prop where
  insert_mem : ∀ G ∈ T, v ∉ G → insert v G ∈ T
  erase_mem : ∀ G ∈ T, v ∈ G → G.erase v ∈ T
  apex_lt : ∀ G ∈ T, ∀ w ∈ G, w ≠ v → v < w

open Classical in
/-- **Cone contraction matrix.** For a family $T$, $v \in \mathbb{N}$ and $k \in \mathbb{N}$, the
matrix with rows indexed by the $(k+1)$-element members and columns by the $k$-element members
of $T$ whose entry at $(\sigma, \tau)$ is $1$ when $v \notin \tau$ and $\sigma = \tau \cup \{v\}$,
and $0$ otherwise. -/
noncomputable def coneMatrix (T : Finset (Finset ℕ)) (v k : ℕ) :
    Matrix (facesOfCard T (k + 1)) (facesOfCard T k) ℚ :=
  fun σ τ => if σ.1 = insert v τ.1 ∧ v ∉ τ.1 then 1 else 0

/-- No element of a member of a cone lies below its apex. -/
theorem filter_lt_apex_eq_empty {T : Finset (Finset ℕ)} {v : ℕ} (hc : IsConeWithApex T v)
    {G : Finset ℕ} (hG : G ∈ T) : G.filter (· < v) = ∅ := by
  ext w
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
  intro hw
  by_cases hwv : w = v
  · exact hwv.symm.le
  · exact (hc.apex_lt G hG w hw hwv).le

/-- For $v \notin A$ and $v \in \rho$, $A \cup \{v\} = \rho$ exactly when
$A = \rho \setminus \{v\}$. -/
theorem insert_eq_iff_eq_erase {A ρ : Finset ℕ} {v : ℕ} (hA : v ∉ A) (hρ : v ∈ ρ) :
    insert v A = ρ ↔ A = ρ.erase v := by
  constructor
  · rintro rfl; rw [erase_insert hA]
  · rintro rfl; exact insert_erase hρ

/-- In a cone with apex $v$, for $\tau \in T$ with $v \notin \tau$, the coefficient of $\rho$ in
$\tau \cup \{v\}$ is $[\tau = \rho]$ minus, when $v \in \rho$, the coefficient of
$\rho \setminus \{v\}$ in $\tau$. -/
theorem bdryCoeff_insert_apex {T : Finset (Finset ℕ)} {v : ℕ} (hc : IsConeWithApex T v)
    {ρ τ : Finset ℕ} (hτ : τ ∈ T) (hvτ : v ∉ τ) :
    bdryCoeff ρ (insert v τ) =
      (if τ = ρ then 1 else 0) - if v ∈ ρ then bdryCoeff (ρ.erase v) τ else 0 := by
  classical
  have hins := hc.insert_mem τ hτ hvτ
  rw [bdryCoeff, sum_insert hvτ, erase_insert hvτ, filter_lt_apex_eq_empty hc hins, card_empty,
    pow_zero, sub_eq_add_neg]
  congr 1
  split_ifs with hvρ
  · rw [bdryCoeff, ← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    have huv : u ≠ v := fun e => hvτ (e ▸ hu)
    have hvu : v < u := hc.apex_lt _ hins u (mem_insert_of_mem hu) huv
    have hvA : v ∉ τ.erase u := fun h => hvτ (mem_of_mem_erase h)
    rw [erase_insert_of_ne huv.symm]
    simp only [insert_eq_iff_eq_erase hvA hvρ]
    rw [filter_insert, ite_eq_left hvu, card_insert_of_notMem (fun h => hvτ (mem_filter.1 h).1),
      pow_succ]
    split_ifs <;> ring
  · rw [neg_zero]
    refine sum_eq_zero fun u hu => ?_
    rw [ite_eq_right_iff]
    intro h
    have huv : u ≠ v := fun e => hvτ (e ▸ hu)
    exact absurd (h ▸ mem_erase.2 ⟨huv.symm, mem_insert_self v τ⟩) hvρ

/-- In a cone with apex $v$, for $\tau \in T$ and $v \in \tau$, $v \in \rho$, the coefficient of
$\rho \setminus \{v\}$ in $\tau$ is $[\tau = \rho]$. -/
theorem bdryCoeff_erase_apex {T : Finset (Finset ℕ)} {v : ℕ} (hc : IsConeWithApex T v)
    {ρ τ : Finset ℕ} (hτ : τ ∈ T) (hvτ : v ∈ τ) (hvρ : v ∈ ρ) :
    bdryCoeff (ρ.erase v) τ = if τ = ρ then 1 else 0 := by
  classical
  rw [bdryCoeff, ← sum_erase_add _ _ hvτ, filter_lt_apex_eq_empty hc hτ, card_empty, pow_zero,
    sum_eq_zero, zero_add]
  · by_cases h : τ = ρ
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro he
      exact h (by rw [← insert_erase hvτ, he, insert_erase hvρ])
  · intro u hu
    rw [ite_eq_right_iff]
    intro he
    have : v ∈ τ.erase u := mem_erase.2 ⟨fun e => (ne_of_mem_erase hu) e.symm, hvτ⟩
    rw [he] at this
    simp at this

/-- Adding the apex to a $k$-element member not containing it gives a $(k+1)$-element member. -/
theorem insert_mem_facesOfCard {T : Finset (Finset ℕ)} {v : ℕ} (hc : IsConeWithApex T v) {k : ℕ}
    (τ : facesOfCard T k) (hvτ : v ∉ τ.1) : insert v τ.1 ∈ facesOfCard T (k + 1) := by
  have hτ := mem_filter.1 τ.2
  exact mem_filter.2 ⟨hc.insert_mem _ hτ.1 hvτ, by rw [card_insert_of_notMem hvτ, hτ.2]⟩

/-- Removing the apex from a $(k+1)$-element member containing it gives a $k$-element member. -/
theorem erase_mem_facesOfCard {T : Finset (Finset ℕ)} {v : ℕ} (hc : IsConeWithApex T v) {k : ℕ}
    (ρ : facesOfCard T (k + 1)) (hvρ : v ∈ ρ.1) : ρ.1.erase v ∈ facesOfCard T k := by
  have hρ := mem_filter.1 ρ.2
  exact mem_filter.2 ⟨hc.erase_mem _ hρ.1 hvρ, by rw [card_erase_of_mem hvρ, hρ.2]; rfl⟩

/-- The entries of $\partial_k H_k$ for the cone contraction $H_k$. -/
theorem boundaryMatrix_mul_coneMatrix_apply {T : Finset (Finset ℕ)} {v : ℕ}
    (hc : IsConeWithApex T v) (k : ℕ) (ρ : facesOfCard T k) (τ : facesOfCard T k) :
    (boundaryMatrix T k * coneMatrix T v k) ρ τ =
      if v ∈ τ.1 then 0 else bdryCoeff ρ.1 (insert v τ.1) := by
  classical
  rw [Matrix.mul_apply]
  split_ifs with hvτ
  · refine Fintype.sum_eq_zero _ fun σ => ?_
    rw [coneMatrix, ite_eq_right (fun h => h.2 hvτ), mul_zero]
  · rw [Fintype.sum_eq_single ⟨_, insert_mem_facesOfCard hc τ hvτ⟩]
    · simp [coneMatrix, boundaryMatrix_apply, hvτ]
    · intro σ hσ
      rw [coneMatrix, ite_eq_right (fun (h : σ.1 = insert v τ.1 ∧ v ∉ τ.1) => hσ (Subtype.ext h.1)),
        mul_zero]

/-- The entries of $H_k \partial_k$ for the cone contraction $H_k$. -/
theorem coneMatrix_mul_boundaryMatrix_apply {T : Finset (Finset ℕ)} {v : ℕ}
    (hc : IsConeWithApex T v) (k : ℕ) (ρ : facesOfCard T (k + 1)) (τ : facesOfCard T (k + 1)) :
    (coneMatrix T v k * boundaryMatrix T k) ρ τ =
      if v ∈ ρ.1 then bdryCoeff (ρ.1.erase v) τ.1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  split_ifs with hvρ
  · rw [Fintype.sum_eq_single ⟨_, erase_mem_facesOfCard hc ρ hvρ⟩]
    · have : ρ.1 = insert v (ρ.1.erase v) := (insert_erase hvρ).symm
      simp only [coneMatrix, boundaryMatrix_apply]
      rw [ite_eq_left ⟨this, notMem_erase v _⟩, one_mul]
    · intro μ hμ
      rw [coneMatrix, ite_eq_right, zero_mul]
      rintro ⟨h1, h2⟩
      exact hμ (Subtype.ext (by change μ.1 = ρ.1.erase v; rw [h1, erase_insert h2]))
  · refine Fintype.sum_eq_zero _ fun μ => ?_
    rw [coneMatrix, ite_eq_right, zero_mul]
    rintro ⟨h1, -⟩
    exact hvρ (h1 ▸ mem_insert_self v _)

/-- **Cone contraction.** For a cone $T$ with apex $v$ and $k \in \mathbb{N}$,
$\partial_{k+1} H_{k+1} + H_k \partial_k = 1$, where $H$ is `coneMatrix T v`. -/
theorem cone_homotopy {T : Finset (Finset ℕ)} {v : ℕ} (hc : IsConeWithApex T v) (k : ℕ) :
    boundaryMatrix T (k + 1) * coneMatrix T v (k + 1) + coneMatrix T v k * boundaryMatrix T k =
      1 := by
  classical
  ext ρ τ
  rw [Matrix.add_apply, boundaryMatrix_mul_coneMatrix_apply hc,
    coneMatrix_mul_boundaryMatrix_apply hc, Matrix.one_apply]
  have hτ := (mem_filter.1 τ.2).1
  by_cases hvτ : v ∈ τ.1
  · rw [ite_eq_left hvτ, zero_add]
    by_cases hvρ : v ∈ ρ.1
    · rw [ite_eq_left hvρ, bdryCoeff_erase_apex hc hτ hvτ hvρ]
      simp only [Subtype.ext_iff, eq_comm]
    · rw [ite_eq_right hvρ, ite_eq_right]
      rintro rfl; exact hvρ hvτ
  · rw [ite_eq_right hvτ, bdryCoeff_insert_apex hc hτ hvτ, sub_add_cancel]
    simp only [Subtype.ext_iff, eq_comm]

/-- For a cone $T$ with apex $v$, $\partial_0 H_0 = 1$. -/
theorem boundaryMatrix_zero_mul_coneMatrix {T : Finset (Finset ℕ)} {v : ℕ}
    (hc : IsConeWithApex T v) : boundaryMatrix T 0 * coneMatrix T v 0 = 1 := by
  classical
  ext ρ τ
  rw [boundaryMatrix_mul_coneMatrix_apply hc, Matrix.one_apply]
  have hρ : ρ.1 = ∅ := card_eq_zero.1 (mem_filter.1 ρ.2).2
  have hτ' : τ.1 = ∅ := card_eq_zero.1 (mem_filter.1 τ.2).2
  have hρτ : ρ = τ := Subtype.ext (hρ.trans hτ'.symm)
  rw [hτ', ite_eq_right (notMem_empty v), bdryCoeff_insert_apex hc (hτ' ▸ (mem_filter.1 τ.2).1)
    (notMem_empty v), ← hτ', hρ, ite_eq_right (notMem_empty v), sub_zero, hρτ]
  simp [hτ']

/-- **Ranks of an exact pair.** For rational matrices with $AB = 0$ and $B H_1 + H_2 A = 1$, the
ranks of $A$ and $B$ add up to the number of columns of $A$. -/
theorem rank_add_rank_of_homotopy {p q r : Type} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] (A : Matrix p q ℚ) (B : Matrix q r ℚ) (H₁ : Matrix r q ℚ) (H₂ : Matrix q p ℚ)
    (hAB : A * B = 0) (hH : B * H₁ + H₂ * A = 1) : A.rank + B.rank = Fintype.card q := by
  classical
  have hker : LinearMap.ker (Matrix.toLin' A) = LinearMap.range (Matrix.toLin' B) := by
    apply le_antisymm
    · intro x hx
      refine ⟨Matrix.toLin' H₁ x, ?_⟩
      have := congrArg (fun M => Matrix.toLin' M x) hH
      simp only [Matrix.toLin'_one, map_add, Matrix.toLin'_mul, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [LinearMap.mem_ker.1 hx, map_zero, add_zero] at this
      exact this
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hAB, map_zero,
        LinearMap.zero_apply]
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [Module.finrank_fintype_fun_eq_card, hker] at this
  exact this

/-- A rational matrix with a right inverse has rank equal to its number of rows. -/
theorem rank_eq_card_of_mul_eq_one {q r : Type} [Fintype q] [Fintype r] [DecidableEq q]
    (B : Matrix q r ℚ) (H₁ : Matrix r q ℚ) (hH : B * H₁ = 1) :
    B.rank = Fintype.card q := by
  classical
  have hsurj : LinearMap.range (Matrix.toLin' B) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨Matrix.toLin' H₁ x, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hH, Matrix.toLin'_one, LinearMap.id_apply]
  change Module.finrank ℚ (LinearMap.range (Matrix.toLin' B)) = _
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- **Cones are acyclic.** For an interval-closed cone $T$ with apex $v$, every reduced Betti
number of $T$ vanishes. -/
theorem reducedBetti_eq_zero_of_isConeWithApex {T : Finset (Finset ℕ)}
    (hT : IsIntervalClosedFamily T) {v : ℕ} (hc : IsConeWithApex T v) (k : ℕ) :
    reducedBetti T k = 0 := by
  classical
  rw [reducedBetti]
  rcases k with _ | j
  · rw [ite_eq_left rfl, rank_eq_card_of_mul_eq_one _ _ (boundaryMatrix_zero_mul_coneMatrix hc)]
    simp
  · rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    have := rank_add_rank_of_homotopy _ _ _ _ (boundaryMatrix_mul_boundaryMatrix_eq_zero hT j)
      (cone_homotopy hc j)
    rw [Fintype.card_coe] at this
    omega

end Cone

section Auxiliary

/-- Removing the empty set from a family does not change its members with $k \ne 0$ elements. -/
theorem facesOfCard_erase_empty (T : Finset (Finset ℕ)) {k : ℕ} (hk : k ≠ 0) :
    facesOfCard (T.erase ∅) k = facesOfCard T k := by
  ext G
  simp only [facesOfCard, mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, h⟩, hc⟩; exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    refine ⟨⟨?_, h⟩, hc⟩
    rintro rfl; simp at hc; omega

/-- For $k \ne 0$, removing the empty set from a family does not change the rank of its
boundary matrix $\partial_k$. -/
theorem rank_boundaryMatrix_erase_empty (T : Finset (Finset ℕ)) {k : ℕ} (hk : k ≠ 0) :
    (boundaryMatrix (T.erase ∅) k).rank = (boundaryMatrix T k).rank := by
  classical
  refine rank_eq_of_apply_eq_mul _ _ (Equiv.subtypeEquivRight fun G => by
      rw [facesOfCard_erase_empty T hk])
    (Equiv.subtypeEquivRight fun G => by rw [facesOfCard_erase_empty T (Nat.succ_ne_zero k)])
    (fun _ => 1) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero) fun τ σ => ?_
  simp only [boundaryMatrix_apply, one_mul]
  rfl

/-- A family without the empty set has augmentation matrix $\partial_0$ of rank $0$. -/
theorem rank_boundaryMatrix_zero_erase_empty (T : Finset (Finset ℕ)) :
    (boundaryMatrix (T.erase ∅) 0).rank = 0 := by
  have : IsEmpty (facesOfCard (T.erase ∅) 0) := by
    rw [isEmpty_subtype]
    intro G hG
    simp only [facesOfCard, mem_filter, mem_erase, card_eq_zero] at hG
    exact hG.1.1 hG.2
  exact le_antisymm ((Matrix.rank_le_card_height _).trans (by simp)) (Nat.zero_le _)

/-- For $k \ge 2$, removing the empty set from a family does not change its reduced Betti number
indexed by $k$. -/
theorem reducedBetti_erase_empty_of_two_le (T : Finset (Finset ℕ)) {k : ℕ} (hk : 2 ≤ k) :
    reducedBetti (T.erase ∅) k = reducedBetti T k := by
  rw [reducedBetti, reducedBetti, ite_eq_right (by omega), ite_eq_right (by omega),
    rank_boundaryMatrix_erase_empty T (by omega), rank_boundaryMatrix_erase_empty T (by omega),
    facesOfCard_erase_empty T (by omega)]

/-- Removing the empty set from a family raises its reduced Betti number indexed by $1$ by the rank
of its augmentation matrix $\partial_0$. -/
theorem reducedBetti_erase_empty_one (T : Finset (Finset ℕ)) :
    reducedBetti (T.erase ∅) 1 = reducedBetti T 1 + (boundaryMatrix T 0).rank := by
  rw [reducedBetti, reducedBetti, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero,
    rank_boundaryMatrix_erase_empty T one_ne_zero, Nat.sub_self,
    rank_boundaryMatrix_zero_erase_empty, facesOfCard_erase_empty T one_ne_zero]
  ring

/-- The power set of a finite set is interval-closed. -/
theorem isIntervalClosedFamily_powerset (G₀ : Finset ℕ) : IsIntervalClosedFamily G₀.powerset :=
  fun _ _ _ hσ _ _ h2 => mem_powerset.2 (h2.trans (mem_powerset.1 hσ))

/-- The power set of a nonempty finite set $G_0 \subseteq \mathbb{N}$ is a cone with apex the
smallest element of $G_0$. -/
theorem isConeWithApex_powerset {G₀ : Finset ℕ} (hG₀ : G₀.Nonempty) :
    IsConeWithApex G₀.powerset (G₀.min' hG₀) where
  insert_mem _ hG _ := mem_powerset.2 (insert_subset (min'_mem _ _) (mem_powerset.1 hG))
  erase_mem _ hG _ := mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 hG))
  apex_lt _ hG _ hw hne := lt_of_le_of_ne (min'_le _ _ (mem_powerset.1 hG hw)) (Ne.symm hne)

/-- **The full simplex is acyclic.** All reduced Betti numbers of the power set of a nonempty finite
set $G_0 \subseteq \mathbb{N}$ (the full simplex on $G_0$ with its empty face) vanish. -/
theorem reducedBetti_powerset {G₀ : Finset ℕ} (hG₀ : G₀.Nonempty) (k : ℕ) :
    reducedBetti G₀.powerset k = 0 :=
  reducedBetti_eq_zero_of_isConeWithApex (isIntervalClosedFamily_powerset G₀)
    (isConeWithApex_powerset hG₀) k

/-- The augmentation matrix $\partial_0$ of the power set of a nonempty finite set has rank $1$. -/
theorem rank_boundaryMatrix_zero_powerset {G₀ : Finset ℕ} (hG₀ : G₀.Nonempty) :
    (boundaryMatrix G₀.powerset 0).rank = 1 := by
  have h := reducedBetti_powerset hG₀ 0
  rw [reducedBetti, ite_eq_left rfl] at h
  have : (facesOfCard G₀.powerset 0).card = 1 := by
    rw [card_eq_one]
    refine ⟨∅, ?_⟩
    ext G
    simp only [facesOfCard, mem_filter, mem_powerset, card_eq_zero, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨empty_subset _, rfl⟩
  rw [this] at h
  omega

/-- The empty family has no members with $k$ elements. -/
theorem facesOfCard_empty (k : ℕ) : facesOfCard ∅ k = ∅ := by
  simp [facesOfCard]

/-- The boundary matrices of the empty family have rank $0$. -/
theorem rank_boundaryMatrix_empty (k : ℕ) : (boundaryMatrix ∅ k).rank = 0 := by
  have : IsEmpty (facesOfCard (∅ : Finset (Finset ℕ)) k) := by
    rw [facesOfCard_empty]; infer_instance
  exact le_antisymm ((Matrix.rank_le_card_height _).trans (by simp)) (Nat.zero_le _)

/-- The boundary coefficient of $\emptyset$ in a singleton is $1$. -/
theorem bdryCoeff_empty_singleton (v : ℕ) : bdryCoeff ∅ {v} = 1 := by
  have : ({v} : Finset ℕ).filter (· < v) = ∅ := by
    ext; simp only [mem_filter, mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; exact lt_irrefl _
  simp [bdryCoeff, this]

/-- **Rank of the augmentation.** If a family $S$ contains $\emptyset$ and a singleton, its
augmentation matrix $\partial_0$ has rank $1$. -/
theorem rank_boundaryMatrix_zero_eq_one {S : Finset (Finset ℕ)} (h0 : ∅ ∈ S) {v : ℕ}
    (hv : {v} ∈ S) : (boundaryMatrix S 0).rank = 1 := by
  classical
  have hrow : (facesOfCard S 0).card = 1 := by
    rw [card_eq_one]
    refine ⟨∅, ?_⟩
    ext G
    simp only [facesOfCard, mem_filter, card_eq_zero, mem_singleton]
    exact ⟨fun h => h.2, fun h => by subst h; exact ⟨h0, rfl⟩⟩
  refine le_antisymm ((Matrix.rank_le_card_height _).trans (by simp [hrow])) ?_
  rw [Nat.one_le_iff_ne_zero]
  intro hr
  have hbot : LinearMap.range (Matrix.toLin' (boundaryMatrix S 0)) = ⊥ :=
    Submodule.finrank_eq_zero.1 hr
  have hG : ({v} : Finset ℕ) ∈ facesOfCard S (0 + 1) := mem_filter.2 ⟨hv, card_singleton v⟩
  have hE : (∅ : Finset ℕ) ∈ facesOfCard S 0 := mem_filter.2 ⟨h0, card_empty⟩
  have hmem := LinearMap.mem_range_self (Matrix.toLin' (boundaryMatrix S 0))
    (Pi.single ⟨_, hG⟩ 1)
  rw [hbot, Submodule.mem_bot] at hmem
  have := congrFun hmem ⟨∅, hE⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one] at this
  simp [boundaryMatrix_apply, bdryCoeff_empty_singleton] at this

/-- Restriction to an upward-closed subfamily commutes with the boundary matrices. -/
theorem toLin'_boundaryMatrix_restrict {T₂ T : Finset (Finset ℕ)} (h : T₂ ⊆ T)
    (hup : ∀ ρ ∈ T₂, ∀ σ ∈ T, ρ ⊆ σ → σ ∈ T₂) (k : ℕ) (x : facesOfCard T (k + 1) → ℚ) :
    Matrix.toLin' (boundaryMatrix T₂ k) (x ∘ facesOfCardMap h (k + 1)) =
      (Matrix.toLin' (boundaryMatrix T k) x) ∘ facesOfCardMap h k := by
  classical
  ext ρ
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, boundaryMatrix_apply,
    Function.comp_apply]
  refine Fintype.sum_of_injective (facesOfCardMap h (k + 1))
    (facesOfCardMap_injective _ (k + 1)) _ _ ?_ (fun σ => rfl)
  intro σ hσ
  have hσ₂ : σ.1 ∉ T₂ := fun hn =>
    hσ ⟨⟨σ.1, mem_filter.2 ⟨hn, (mem_filter.1 σ.2).2⟩⟩, rfl⟩
  have hρ := (mem_filter.1 ρ.2).1
  rw [show (facesOfCardMap h k ρ).1 = ρ.1 from rfl, bdryCoeff_eq_zero_of_not_subset
    (fun hs => hσ₂ (hup _ hρ _ (mem_filter.1 σ.2).1 hs)), zero_mul]

/-- **Restriction to an upper subfamily.** For a subfamily $T_2 \subseteq T$ of an interval-closed
family $T$ such that every member of $T$ containing a member of $T_2$ lies in $T_2$, the chain
map $C(T) \to C(T_2)$ restricting chains to the members of $T_2$. -/
noncomputable def simplicialRestriction {T₂ T : Finset (Finset ℕ)} (h : T₂ ⊆ T)
    (hup : ∀ ρ ∈ T₂, ∀ σ ∈ T, ρ ⊆ σ → σ ∈ T₂) (hT : IsIntervalClosedFamily T)
    (hT₂ : IsIntervalClosedFamily T₂) :
    simplicialChainComplex T hT ⟶ simplicialChainComplex T₂ hT₂ :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (facesOfCardMap h (n + 1))))
    fun n => by
      rw [simplicialChainComplex_d, simplicialChainComplex_d]
      exact ModuleCat.hom_ext
        (LinearMap.ext fun x => toLin'_boundaryMatrix_restrict h hup (n + 1) x)

/-- Restriction along an equality of families is an isomorphism of chain complexes. -/
theorem isIso_simplicialRestriction {T₂ T : Finset (Finset ℕ)} (h : T₂ = T)
    (hT : IsIntervalClosedFamily T) (hT₂ : IsIntervalClosedFamily T₂) :
    IsIso (simplicialRestriction h.le (fun _ _ _ hσ _ => h ▸ hσ) hT hT₂) := by
  subst h
  have : ∀ n, IsIso ((simplicialRestriction le_rfl (fun _ _ _ hσ _ => hσ) hT hT₂).f n) := by
    intro n
    have : facesOfCardMap (le_refl T₂) (n + 1) = id := by
      funext τ; rfl
    change IsIso (ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (facesOfCardMap (le_refl T₂) (n + 1))))
    have h2 : LinearMap.funLeft ℚ ℚ (id : facesOfCard T₂ (n + 1) → facesOfCard T₂ (n + 1)) =
        LinearMap.id := by
      ext; rfl
    rw [this, h2, ModuleCat.ofHom_id]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The homology of the simplicial chain complex is finite-dimensional. -/
instance {T : Finset (Finset ℕ)} (hT : IsIntervalClosedFamily T) (n : ℕ) :
    FiniteDimensional ℚ ((simplicialChainComplex T hT).homology n) := by
  have : FiniteDimensional ℚ ((simplicialChainComplex T hT).sc n).X₂ :=
    inferInstanceAs (FiniteDimensional ℚ ((simplicialChainComplex T hT).X n))
  exact ShortComplex.finiteDimensional_homology _

end Auxiliary

end MathlibExt.AlgebraicTopology.SimplicialComplex
