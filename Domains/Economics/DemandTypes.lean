/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Demand types of valuations of indivisible goods

An agent values bundles of $n$ indivisible goods, integer vectors in a finite set
$A \subseteq \mathbb{Z}^n$, by a valuation $u : A \to \mathbb{R}$, and has quasilinear utility
$u(x) - p \cdot x$ at the prices $p \in \mathbb{R}^n$. The prices at which more than one bundle is
demanded form the locus of indifference prices $L_u$, a finite union of the sets $P_{xy}$ of
prices at which two distinct bundles $x$ and $y$ are both demanded. Its facets are the sets
$P_{xy}$ of dimension $n - 1$, each normal to $x - y$; the demand type defined by a set
$\mathcal D$ of primitive integer vectors consists of the valuations all of whose facets have a
normal vector in $\mathcal D$. These are the definitions of Baldwin and Klemperer.

## Main definitions

* `demandSet`, `indifferenceLocus`, `uniqueDemandRegion`: the demand sets $D_u(p)$, the locus of
  indifference prices $L_u$ and the unique demand regions.
* `pairDemandSet`: the set $P_{xy}$ of prices at which the bundles $x$ and $y$ are both demanded.
* `IsFacet`, `IsNormal`: the facets of $L_u$ and the integer vectors normal to a set of prices.
* `IsDemandTypeVectors`, `IsOfDemandType`: the sets of vectors that define demand types, and the
  valuations of a demand type.

## Implementation notes

Bundles are vectors `Fin n → ℤ` in a finite set `A`, a valuation is a function `A → ℝ`, and
prices are vectors `Fin n → ℝ`. The dimension of a set of prices is that of the vector space
spanned by the differences of its points, the direction of its affine hull; a facet is required
to be nonempty, the empty set having dimension $-1$, which the source's footnote 7 leaves implicit.
A demand type is defined for any set of integer vectors; `isOfDemandType_iff` gives the reading
for the sets of nonzero primitive integer vectors closed under negation of the source.

The facts that the page derives from the definitions are public lemmas: `mem_pairDemandSet`,
`pairDemandSet_subset_indifferenceLocus` and `indifferenceLocus_eq_iUnion` ($L_u$ is the union of
the sets $P_{xy}$), `dotProduct_sub_eq_of_mem_pairDemandSet` and
`finrank_vectorSpan_pairDemandSet_le` ($P_{xy}$ lies in a hyperplane), `isFacet_iff` (the facets
are the sets $P_{xy}$ of dimension $n - 1$), `isNormal_iff_of_isFacet` and
`exists_eq_smul_of_isFacet` (facet normals are parallel to $x - y$), `exists_primitive_normal`
and `eq_or_eq_neg_of_isNormal` (the primitive normal of a facet, unique up to sign),
`isClosed_indifferenceLocus`, `uniqueDemandRegion_eq`, `isOpen_uniqueDemandRegion` and
`compl_indifferenceLocus_eq_iUnion` (the unique demand regions are open and cover the complement of
$L_u$), `demandSet_nonempty`, `isOfDemandType_iff` and `IsOfDemandType.mono`.

## References

* E. Baldwin and P. Klemperer, *Understanding preferences: "demand types", and the existence of
  equilibrium with indivisibilities*, Econometrica 87 (2019), 867–932.
-/

@[expose] public section

open Finset Module

namespace Domains.Economics.DemandTypes

variable {n : ℕ}

-- An integer vector, a bundle or a direction, as a real vector.
def toReal (x : Fin n → ℤ) : Fin n → ℝ := fun i => (x i : ℝ)

-- The coordinates of `toReal x`.
@[simp] theorem toReal_apply (x : Fin n → ℤ) (i : Fin n) : toReal x i = (x i : ℝ) := rfl

-- `toReal` preserves zero.
@[simp] theorem toReal_zero : toReal (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

-- `toReal` preserves differences.
theorem toReal_sub (x y : Fin n → ℤ) : toReal (x - y) = toReal x - toReal y := by
  ext i
  simp

-- `toReal` is injective.
theorem toReal_injective : Function.Injective (toReal : (Fin n → ℤ) → Fin n → ℝ) := by
  intro x y h
  ext i
  have hi := congrFun h i
  simp only [toReal_apply] at hi
  exact_mod_cast hi

variable {A : Finset (Fin n → ℤ)}

-- The quasilinear utility `u(x) - p · x` of the bundle `x` at the prices `p`.
def surplus (u : A → ℝ) (p : Fin n → ℝ) (x : A) : ℝ := u x - p ⬝ᵥ toReal (x : Fin n → ℤ)

/-- **Demand set.** Let $u : A \to \mathbb{R}$ be a valuation on a finite set
$A \subseteq \mathbb{Z}^n$ of bundles of $n$ indivisible goods. At a price vector
$p \in \mathbb{R}^n$, the demand set $D_u(p) = \operatorname{arg\,max}_{x \in A} (u(x) - p \cdot x)$
is the set of bundles of $A$ that maximize the quasilinear utility $u(x) - p \cdot x$.

Source: E. Baldwin and P. Klemperer, *Understanding preferences: "demand types", and the existence
of equilibrium with indivisibilities*, Econometrica 87 (2019), 867–932, Sections 2.1 and 2.2 (the
published version, the version read). -/
noncomputable def demandSet (u : A → ℝ) (p : Fin n → ℝ) : Finset A := by
  classical exact univ.filter fun x => ∀ z, surplus u p z ≤ surplus u p x

/-- **Locus of indifference prices.** Let $u : A \to \mathbb{R}$ be a valuation on a finite set
$A \subseteq \mathbb{Z}^n$, with demand sets $D_u(p)$. The locus of indifference prices is
$L_u = \{p \in \mathbb{R}^n : |D_u(p)| > 1\}$, the set of prices at which more than one bundle is
demanded.

Source: E. Baldwin and P. Klemperer, *Understanding preferences: "demand types", and the existence
of equilibrium with indivisibilities*, Econometrica 87 (2019), 867–932, Section 2.2,
Definition 2.1 (the published version, the version read). -/
def indifferenceLocus (u : A → ℝ) : Set (Fin n → ℝ) := {p | 1 < (demandSet u p).card}

/-- **Unique demand region.** Let $u : A \to \mathbb{R}$ be a valuation on a finite set
$A \subseteq \mathbb{Z}^n$, with demand sets $D_u(p)$. The unique demand region of a bundle
$x \in A$ is the set $\{p \in \mathbb{R}^n : D_u(p) = \{x\}\}$ of prices at which $x$ is the only
bundle demanded.

Source: E. Baldwin and P. Klemperer, *Understanding preferences: "demand types", and the existence
of equilibrium with indivisibilities*, Econometrica 87 (2019), 867–932, Section 2.2,
Definition 2.2 (the published version, the version read). -/
def uniqueDemandRegion (u : A → ℝ) (x : A) : Set (Fin n → ℝ) := {p | demandSet u p = {x}}

/-- **Prices at which two bundles are demanded.** Let $u : A \to \mathbb{R}$ be a valuation on a
finite set $A \subseteq \mathbb{Z}^n$. For bundles $x, y \in A$, $P_{xy}$ is the set of prices
$p \in \mathbb{R}^n$ with $u(x) - p \cdot x = u(y) - p \cdot y \ge u(z) - p \cdot z$ for every
$z \in A$.

Source: introduced here, for the sets $\{p \in L_u : x_1, x_2 \in D_u(p)\}$ of E. Baldwin and
P. Klemperer, *Understanding preferences: "demand types", and the existence of equilibrium with
indivisibilities*, Econometrica 87 (2019), 867–932, Section 2.2, Definition 2.2 (the published
version, the version read). -/
def pairDemandSet (u : A → ℝ) (x y : A) : Set (Fin n → ℝ) :=
  {p | surplus u p x = surplus u p y ∧ ∀ z, surplus u p z ≤ surplus u p x}

/-- **Facet of the locus of indifference prices.** Let $u : A \to \mathbb{R}$ be a valuation on a
finite set $A \subseteq \mathbb{Z}^n$, with demand sets $D_u(p)$ and locus of indifference prices
$L_u$. A set $F \subseteq \mathbb{R}^n$ is a facet of $L_u$ if there are bundles $x_1 \ne x_2$ in
$A$ with $F = \{p \in L_u : x_1, x_2 \in D_u(p)\}$, and $F$ has dimension $n - 1$: it is nonempty
and the differences $p - q$ of its points span a vector space of dimension $n - 1$, the
direction of its affine hull.

Source: E. Baldwin and P. Klemperer, *Understanding preferences: "demand types", and the existence
of equilibrium with indivisibilities*, Econometrica 87 (2019), 867–932, Section 2.2,
Definition 2.2 and footnote 7 (the published version, the version read). -/
def IsFacet (u : A → ℝ) (F : Set (Fin n → ℝ)) : Prop :=
  ∃ x₁ x₂ : A, x₁ ≠ x₂ ∧
    F = {p | p ∈ indifferenceLocus u ∧ x₁ ∈ demandSet u p ∧ x₂ ∈ demandSet u p} ∧
    F.Nonempty ∧ (finrank ℝ (vectorSpan ℝ F) : ℤ) = n - 1

/-- **Normal vector of a set of prices.** An integer vector $v \in \mathbb{Z}^n$ is normal to a set
$F \subseteq \mathbb{R}^n$ if $(p - q) \cdot v = 0$ for all $p, q \in F$.

Source: introduced here, for the normal vectors of facets of E. Baldwin and P. Klemperer,
*Understanding preferences: "demand types", and the existence of equilibrium with
indivisibilities*, Econometrica 87 (2019), 867–932, Section 2.2 (the published version, the
version read). -/
def IsNormal (F : Set (Fin n → ℝ)) (v : Fin n → ℤ) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, (p - q) ⬝ᵥ toReal v = 0

/-- **Vectors defining a demand type.** A set $\mathcal D \subseteq \mathbb{Z}^n$ consists of
nonzero primitive integer vectors, whose coordinates have greatest common divisor $1$, and is
closed under negation: $-v \in \mathcal D$ whenever $v \in \mathcal D$.

Source: E. Baldwin and P. Klemperer, *Understanding preferences: "demand types", and the existence
of equilibrium with indivisibilities*, Econometrica 87 (2019), 867–932, Section 3.1,
Definition 3.1, with primitive integer vectors as in Section 2.2 (the published version, the
version read). -/
def IsDemandTypeVectors (D : Set (Fin n → ℤ)) : Prop :=
  (∀ v ∈ D, v ≠ 0 ∧ univ.gcd v = 1) ∧ ∀ v ∈ D, -v ∈ D

/-- **Demand type.** Let $\mathcal D \subseteq \mathbb{Z}^n$ be a set of integer vectors. A
valuation $u : A \to \mathbb{R}$ on a finite set $A \subseteq \mathbb{Z}^n$ is of the demand type
defined by $\mathcal D$ if every facet of its locus of indifference prices $L_u$ has a normal
vector in $\mathcal D$.

Source: introduced here, for the demand types of E. Baldwin and P. Klemperer, *Understanding
preferences: "demand types", and the existence of equilibrium with indivisibilities*,
Econometrica 87 (2019), 867–932, Section 3.1, Definition 3.1 (the published version, the version
read), which are defined there for sets $\mathcal D$ of nonzero primitive integer vectors closed
under negation. -/
def IsOfDemandType (D : Set (Fin n → ℤ)) (u : A → ℝ) : Prop :=
  ∀ F, IsFacet u F → ∃ v ∈ D, IsNormal F v

/-! ### Demand sets and the locus of indifference prices -/

section Locus

variable {u : A → ℝ} {p : Fin n → ℝ}

-- Membership in a demand set.
theorem mem_demandSet {x : A} : x ∈ demandSet u p ↔ ∀ z, surplus u p z ≤ surplus u p x := by
  classical
  simp [demandSet]

-- With some bundle available, some bundle is demanded at every price.
theorem demandSet_nonempty (hA : A.Nonempty) (p : Fin n → ℝ) : (demandSet u p).Nonempty := by
  have : Nonempty A := hA.to_subtype
  obtain ⟨x, -, hx⟩ := exists_max_image univ (surplus u p) univ_nonempty
  exact ⟨x, mem_demandSet.2 fun z => hx z (mem_univ z)⟩

-- `P_xy` is the set of prices at which both `x` and `y` are demanded.
theorem mem_pairDemandSet {x y : A} :
    p ∈ pairDemandSet u x y ↔ x ∈ demandSet u p ∧ y ∈ demandSet u p := by
  simp only [pairDemandSet, Set.mem_ofPred_eq, mem_demandSet]
  constructor
  · rintro ⟨hxy, h⟩
    exact ⟨h, fun z => (h z).trans hxy.le⟩
  · rintro ⟨hx, hy⟩
    exact ⟨le_antisymm (hy x) (hx y), hx⟩

-- For `x ≠ y`, `P_xy` lies in the locus of indifference prices.
theorem pairDemandSet_subset_indifferenceLocus {x y : A} (hxy : x ≠ y) :
    pairDemandSet u x y ⊆ indifferenceLocus u := by
  intro p hp
  obtain ⟨hx, hy⟩ := mem_pairDemandSet.1 hp
  exact one_lt_card.2 ⟨x, hx, y, hy, hxy⟩

-- The locus of indifference prices is the union of the sets `P_xy` for `x ≠ y`.
theorem indifferenceLocus_eq_iUnion :
    indifferenceLocus u = ⋃ (x : A) (y : A) (_ : x ≠ y), pairDemandSet u x y := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < (demandSet u p).card from hp)
    exact ⟨x, y, hxy, mem_pairDemandSet.2 ⟨hx, hy⟩⟩
  · rintro ⟨x, y, hxy, hp⟩
    exact pairDemandSet_subset_indifferenceLocus hxy hp

-- For `x ≠ y`, the prices of the locus at which `x` and `y` are demanded form `P_xy`.
theorem setOf_mem_indifferenceLocus_eq_pairDemandSet {x y : A} (hxy : x ≠ y) :
    {p | p ∈ indifferenceLocus u ∧ x ∈ demandSet u p ∧ y ∈ demandSet u p} =
      pairDemandSet u x y := by
  ext p
  constructor
  · rintro ⟨-, h⟩
    exact mem_pairDemandSet.2 h
  · intro hp
    exact ⟨pairDemandSet_subset_indifferenceLocus hxy hp, mem_pairDemandSet.1 hp⟩

-- The facets of `L_u` are the nonempty sets `P_xy`, for `x ≠ y`, of dimension `n - 1`.
theorem isFacet_iff {F : Set (Fin n → ℝ)} :
    IsFacet u F ↔ ∃ x y : A, x ≠ y ∧ F = pairDemandSet u x y ∧ F.Nonempty ∧
      (finrank ℝ (vectorSpan ℝ F) : ℤ) = n - 1 := by
  constructor
  · rintro ⟨x, y, hxy, hF, hne, hdim⟩
    exact ⟨x, y, hxy, hF.trans (setOf_mem_indifferenceLocus_eq_pairDemandSet hxy), hne, hdim⟩
  · rintro ⟨x, y, hxy, hF, hne, hdim⟩
    exact ⟨x, y, hxy, hF.trans (setOf_mem_indifferenceLocus_eq_pairDemandSet hxy).symm, hne,
      hdim⟩

end Locus

/-! ### Hyperplanes and normal vectors -/

section Normals

variable {u : A → ℝ}

-- At a price of `P_xy`, `p · (x - y) = u(x) - u(y)`.
theorem dotProduct_sub_eq_of_mem_pairDemandSet {x y : A} {p : Fin n → ℝ}
    (hp : p ∈ pairDemandSet u x y) :
    p ⬝ᵥ toReal ((x : Fin n → ℤ) - (y : Fin n → ℤ)) = u x - u y := by
  have h := hp.1
  simp only [surplus] at h
  rw [toReal_sub, dotProduct_sub]
  linarith

-- The linear functional `p ↦ p · d`.
private def dotL (d : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun p := p ⬝ᵥ d
  map_add' p q := add_dotProduct p q d
  map_smul' c p := by simp [smul_dotProduct]

private theorem dotL_apply (d p : Fin n → ℝ) : dotL d p = p ⬝ᵥ d := rfl

-- For `x ≠ y`, the vector `x - y` is nonzero.
private theorem toReal_sub_ne_zero {x y : A} (hxy : x ≠ y) :
    toReal ((x : Fin n → ℤ) - (y : Fin n → ℤ)) ≠ 0 := by
  intro h
  apply hxy
  apply Subtype.ext
  rw [← toReal_zero] at h
  exact sub_eq_zero.1 (toReal_injective h)

-- For `d ≠ 0`, the kernel of `p ↦ p · d` has dimension `n - 1`.
private theorem finrank_ker_dotL {d : Fin n → ℝ} (hd : d ≠ 0) :
    (finrank ℝ (LinearMap.ker (dotL d)) : ℤ) = n - 1 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (dotL d)
  have hdd : d ⬝ᵥ d ≠ 0 := fun h => hd (dotProduct_self_eq_zero.1 h)
  have hsurj : LinearMap.range (dotL d) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨(c / (d ⬝ᵥ d)) • d, ?_⟩
    rw [dotL_apply, smul_dotProduct, smul_eq_mul]
    field_simp
  rw [hsurj, finrank_top, finrank_self, Module.finrank_fin_fun] at hrank
  omega

-- The differences of points of `P_xy` are orthogonal to `x - y`.
private theorem vectorSpan_pairDemandSet_le {x y : A} :
    vectorSpan ℝ (pairDemandSet u x y) ≤
      LinearMap.ker (dotL (toReal ((x : Fin n → ℤ) - (y : Fin n → ℤ)))) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨p, hp, q, hq, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, dotL_apply, vsub_eq_sub, sub_dotProduct,
    dotProduct_sub_eq_of_mem_pairDemandSet hp, dotProduct_sub_eq_of_mem_pairDemandSet hq,
    sub_self]

-- For `x ≠ y`, `P_xy` has dimension at most `n - 1`.
theorem finrank_vectorSpan_pairDemandSet_le {x y : A} (hxy : x ≠ y) :
    (finrank ℝ (vectorSpan ℝ (pairDemandSet u x y)) : ℤ) ≤ n - 1 := by
  rw [← finrank_ker_dotL (toReal_sub_ne_zero hxy)]
  exact_mod_cast Submodule.finrank_mono vectorSpan_pairDemandSet_le

-- A facet `F = P_xy` spans the hyperplane orthogonal to `x - y`.
private theorem vectorSpan_eq_ker {F : Set (Fin n → ℝ)} (hF : IsFacet u F) {x y : A}
    (hxy : x ≠ y) (hFxy : F = pairDemandSet u x y) :
    vectorSpan ℝ F = LinearMap.ker (dotL (toReal ((x : Fin n → ℤ) - (y : Fin n → ℤ)))) := by
  obtain ⟨-, -, -, -, -, hdim⟩ := hF
  subst hFxy
  refine Submodule.eq_of_le_of_finrank_eq vectorSpan_pairDemandSet_le ?_
  have := finrank_ker_dotL (toReal_sub_ne_zero hxy)
  omega

-- The integer vectors normal to a facet `F = P_xy` are the real multiples of `x - y`.
theorem isNormal_iff_of_isFacet {F : Set (Fin n → ℝ)} (hF : IsFacet u F) {x y : A} (hxy : x ≠ y)
    (hFxy : F = pairDemandSet u x y) {v : Fin n → ℤ} :
    IsNormal F v ↔ ∃ t : ℝ, toReal v = t • toReal ((x : Fin n → ℤ) - (y : Fin n → ℤ)) := by
  set d := toReal ((x : Fin n → ℤ) - (y : Fin n → ℤ)) with hd
  constructor
  · intro hv
    have hle : LinearMap.ker (dotL d) ≤ LinearMap.ker (dotL (toReal v)) := by
      rw [← vectorSpan_eq_ker hF hxy hFxy, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hv p hp q hq
    have hdd : d ⬝ᵥ d ≠ 0 := fun h => toReal_sub_ne_zero hxy (dotProduct_self_eq_zero.1 h)
    set q₀ := (1 / (d ⬝ᵥ d)) • d with hq₀def
    have hq₀ : q₀ ⬝ᵥ d = 1 := by
      rw [hq₀def, smul_dotProduct, smul_eq_mul]
      field_simp
    refine ⟨q₀ ⬝ᵥ toReal v, ?_⟩
    ext i
    have hk : Pi.single i 1 - d i • q₀ ∈ LinearMap.ker (dotL d) := by
      rw [LinearMap.mem_ker, dotL_apply, sub_dotProduct, single_dotProduct, smul_dotProduct, hq₀]
      simp
    have h := hle hk
    rw [LinearMap.mem_ker, dotL_apply, sub_dotProduct, single_dotProduct, smul_dotProduct] at h
    simp only [one_mul, smul_eq_mul] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination h
  · rintro ⟨t, ht⟩ p hp q hq
    subst hFxy
    rw [ht, dotProduct_smul, sub_dotProduct, dotProduct_sub_eq_of_mem_pairDemandSet hp,
      dotProduct_sub_eq_of_mem_pairDemandSet hq, sub_self, smul_zero]

-- If a facet is both `P_xy` and `P_x'y'`, then `x' - y'` is a real multiple of `x - y`.
theorem exists_eq_smul_of_isFacet {F : Set (Fin n → ℝ)} (hF : IsFacet u F) {x y x' y' : A}
    (hxy : x ≠ y) (hFxy : F = pairDemandSet u x y) (hFxy' : F = pairDemandSet u x' y') :
    ∃ t : ℝ, toReal ((x' : Fin n → ℤ) - (y' : Fin n → ℤ)) =
      t • toReal ((x : Fin n → ℤ) - (y : Fin n → ℤ)) := by
  refine (isNormal_iff_of_isFacet hF hxy hFxy).1 ?_
  intro p hp q hq
  rw [hFxy'] at hp hq
  rw [sub_dotProduct, dotProduct_sub_eq_of_mem_pairDemandSet hp,
    dotProduct_sub_eq_of_mem_pairDemandSet hq, sub_self]

-- A facet `F = P_xy` has a primitive integer normal vector `v`, with `x - y` a multiple of `v`.
theorem exists_primitive_normal {F : Set (Fin n → ℝ)} (hF : IsFacet u F) {x y : A}
    (hxy : x ≠ y) (hFxy : F = pairDemandSet u x y) :
    ∃ v : Fin n → ℤ, univ.gcd v = 1 ∧ IsNormal F v ∧
      (x : Fin n → ℤ) - (y : Fin n → ℤ) = univ.gcd ((x : Fin n → ℤ) - (y : Fin n → ℤ)) • v := by
  -- A facet exists only for at least one good.
  have hn : (univ : Finset (Fin n)).Nonempty := by
    obtain ⟨-, -, -, -, -, hdim⟩ := hF
    have : 0 < n := by omega
    exact univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 this)
  obtain ⟨v, hv, hgcd⟩ := extract_gcd ((x : Fin n → ℤ) - (y : Fin n → ℤ)) hn
  set g := univ.gcd ((x : Fin n → ℤ) - (y : Fin n → ℤ)) with hgdef
  have hg : g ≠ 0 := by
    intro h0
    rw [hgdef, Finset.gcd_eq_zero_iff] at h0
    exact toReal_sub_ne_zero hxy (by ext i; simp [h0 i (mem_univ i)])
  have hxyv : (x : Fin n → ℤ) - (y : Fin n → ℤ) = g • v := by
    ext i
    simp [hv i (mem_univ i)]
  refine ⟨v, hgcd, (isNormal_iff_of_isFacet hF hxy hFxy).2 ⟨1 / (g : ℝ), ?_⟩, hxyv⟩
  rw [hxyv]
  ext i
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg
  simp only [toReal_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  field_simp

-- Two primitive integer normal vectors of a facet are equal up to sign.
theorem eq_or_eq_neg_of_isNormal {F : Set (Fin n → ℝ)} (hF : IsFacet u F) {v w : Fin n → ℤ}
    (hv : univ.gcd v = 1) (hw : univ.gcd w = 1) (hnv : IsNormal F v) (hnw : IsNormal F w) :
    v = w ∨ v = -w := by
  obtain ⟨x, y, hxy, hFxy, -, -⟩ := isFacet_iff.1 hF
  obtain ⟨s, hs⟩ := (isNormal_iff_of_isFacet hF hxy hFxy).1 hnv
  obtain ⟨t, ht⟩ := (isNormal_iff_of_isFacet hF hxy hFxy).1 hnw
  have hw0 : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.gcd_eq_zero_iff.2 fun i _ => h i] at hw
    exact zero_ne_one hw
  obtain ⟨i, hi⟩ := hw0
  -- The coordinates of `v` and `w` are proportional.
  have key : ∀ j, v j * w i = v i * w j := by
    intro j
    have h1 := congrFun hs j
    have h2 := congrFun hs i
    have h3 := congrFun ht j
    have h4 := congrFun ht i
    simp only [toReal_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4
    have : ((v j * w i : ℤ) : ℝ) = ((v i * w j : ℤ) : ℝ) := by
      push_cast
      rw [h1, h2, h3, h4]
      ring
    exact_mod_cast this
  -- So `w i ∣ v i` and `v i ∣ w i`, by the primitivity of `w` and `v`.
  have hwv : w i ∣ v i := by
    have : w i ∣ univ.gcd fun j => v i * w j :=
      dvd_gcd_iff.2 fun j _ => ⟨v j, by rw [← key j]; ring⟩
    rwa [Finset.gcd_mul_left, hw, mul_one, dvd_normalize_iff] at this
  have hvw : v i ∣ w i := by
    have : v i ∣ univ.gcd fun j => v j * w i :=
      dvd_gcd_iff.2 fun j _ => ⟨w j, by rw [key j]⟩
    rwa [Finset.gcd_mul_right, hv, one_mul, dvd_normalize_iff] at this
  rcases Int.associated_iff.1 (associated_of_dvd_dvd hvw hwv) with h | h
  · left
    ext j
    have := key j
    rw [h] at this
    exact mul_right_cancel₀ hi (by rw [this, mul_comm])
  · right
    ext j
    have := key j
    rw [h] at this
    exact mul_right_cancel₀ hi (by rw [this]; simp; ring)

end Normals

/-! ### Topology of the locus and the unique demand regions -/

section Topology

variable {u : A → ℝ}

private theorem continuous_surplus (x : A) : Continuous fun p : Fin n → ℝ => surplus u p x := by
  unfold surplus dotProduct
  fun_prop

-- `P_xy` is closed.
theorem isClosed_pairDemandSet (x y : A) : IsClosed (pairDemandSet u x y) := by
  have : pairDemandSet u x y = {p | surplus u p x = surplus u p y} ∩
      ⋂ z, {p | surplus u p z ≤ surplus u p x} := by
    ext p
    simp [pairDemandSet]
  rw [this]
  exact (isClosed_eq (continuous_surplus x) (continuous_surplus y)).inter
    (isClosed_iInter fun z => isClosed_le (continuous_surplus z) (continuous_surplus x))

-- The locus of indifference prices is closed.
theorem isClosed_indifferenceLocus : IsClosed (indifferenceLocus u) := by
  rw [indifferenceLocus_eq_iUnion]
  exact isClosed_iUnion_of_finite fun x => isClosed_iUnion_of_finite fun y =>
    isClosed_iUnion_of_finite fun _ => isClosed_pairDemandSet x y

-- The unique demand region of `x` is the set of prices at which `x` beats every other bundle.
theorem uniqueDemandRegion_eq (x : A) :
    uniqueDemandRegion u x = {p | ∀ z, z ≠ x → surplus u p z < surplus u p x} := by
  ext p
  simp only [uniqueDemandRegion, Set.mem_ofPred_eq]
  constructor
  · intro h z hz
    by_contra hle
    push Not at hle
    have hx : x ∈ demandSet u p := h ▸ mem_singleton_self x
    have hzD : z ∈ demandSet u p := mem_demandSet.2 fun w => (mem_demandSet.1 hx w).trans hle
    rw [h, mem_singleton] at hzD
    exact hz hzD
  · intro h
    ext z
    rw [mem_singleton, mem_demandSet]
    constructor
    · intro hz
      by_contra hzx
      exact absurd (hz x) (not_le.2 (h z hzx))
    · rintro rfl w
      rcases eq_or_ne w z with rfl | hw
      · exact le_rfl
      · exact (h w hw).le

-- The unique demand regions are open.
theorem isOpen_uniqueDemandRegion (x : A) : IsOpen (uniqueDemandRegion u x) := by
  rw [uniqueDemandRegion_eq]
  have : {p : Fin n → ℝ | ∀ z, z ≠ x → surplus u p z < surplus u p x} =
      ⋂ z, ⋂ (_ : z ≠ x), {p | surplus u p z < surplus u p x} := by
    ext p
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun z => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_surplus z) (continuous_surplus x)

-- With some bundle available, the unique demand regions cover the complement of the locus.
theorem compl_indifferenceLocus_eq_iUnion (hA : A.Nonempty) :
    (indifferenceLocus u)ᶜ = ⋃ x, uniqueDemandRegion u x := by
  ext p
  simp only [Set.mem_compl_iff, indifferenceLocus, Set.mem_ofPred_eq, not_lt, Set.mem_iUnion,
    uniqueDemandRegion]
  constructor
  · intro h
    exact card_eq_one.1 (le_antisymm h (card_pos.2 (demandSet_nonempty hA p)))
  · rintro ⟨x, hx⟩
    rw [hx, card_singleton]

end Topology

/-! ### Demand types -/

section DemandType

variable {u : A → ℝ}

-- For a set of nonzero primitive vectors closed under negation, a valuation is of its demand
-- type exactly when every primitive normal vector of each facet belongs to it.
theorem isOfDemandType_iff {D : Set (Fin n → ℤ)} (hD : IsDemandTypeVectors D) :
    IsOfDemandType D u ↔
      ∀ F, IsFacet u F → ∀ v : Fin n → ℤ, univ.gcd v = 1 → IsNormal F v → v ∈ D := by
  constructor
  · intro h F hF v hv hnv
    obtain ⟨w, hwD, hnw⟩ := h F hF
    rcases eq_or_eq_neg_of_isNormal hF hv (hD.1 w hwD).2 hnv hnw with rfl | rfl
    · exact hwD
    · exact hD.2 _ hwD
  · intro h F hF
    obtain ⟨x, y, hxy, hFxy, -, -⟩ := isFacet_iff.1 hF
    obtain ⟨v, hv, hnv, -⟩ := exists_primitive_normal hF hxy hFxy
    exact ⟨v, h F hF v hv hnv, hnv⟩

-- A valuation of a demand type is of every demand type defined by a larger set of vectors.
theorem IsOfDemandType.mono {D D' : Set (Fin n → ℤ)} (hDD' : D ⊆ D') (h : IsOfDemandType D u) :
    IsOfDemandType D' u :=
  fun F hF => (h F hF).imp fun _ hv => ⟨hDD' hv.1, hv.2⟩

end DemandType

end Domains.Economics.DemandTypes
