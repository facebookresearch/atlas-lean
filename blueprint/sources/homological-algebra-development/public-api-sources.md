# Public API source checkpoints

The following public source snapshots were read on 2026-12-07. Each is an open contribution with Native validation pending for the recorded head. Public source availability and PR readiness are separate from implementation acceptance. No graph statement or proof credit is assigned by this table.

| Source | Mathematical interface | Recorded head | PR state | Native |
| --- | --- | --- | --- | --- |
| [#24516](https://github.com/facebookresearch/atlas-lean/pull/24516) | Cofree injective resolutions and Cartan–Eilenberg records | `ade5e699baad550300efdcddbc551860b1225ec9` | Open Draft | Pending |
| [#24521](https://github.com/facebookresearch/atlas-lean/pull/24521) | Coefficient cokernel coordinates and native cohomology naturality | `55d2356a07748aa8855cb7179be14aa2e9e01f21` | Open Draft | Pending |
| [#24526](https://github.com/facebookresearch/atlas-lean/pull/24526) | Mixed coefficients and split SBI sequence naturality | `db3fd138834ec46787ff37d7a85512d822a5018b` | Open Draft | Pending |
| [#24531](https://github.com/facebookresearch/atlas-lean/pull/24531) | Hochschild normalization change maps and positive cycle classes | `37f80d7cb670167f9ea963ffe91b8e5b1fc9d2cf` | Open Draft | Pending |
| [#24535](https://github.com/facebookresearch/atlas-lean/pull/24535) | Explicit square maps and higher coherence composition | `c84f303232bff873b756e5f7fee149a9a7031e42` | Open Draft | Pending |
| [#24543](https://github.com/facebookresearch/atlas-lean/pull/24543) | Cyclic coefficient long exact sequences and connecting periodicity | `971b228fd86cc63b218f137c6bc3bb350ae3121c` | Open Draft | Pending |
| [#24556](https://github.com/facebookresearch/atlas-lean/pull/24556) | Add inverse cochain tower holim and native coefficient comparisons | `610aa183cf1c876022687ccdb865f9ed3f494461` | Open Draft | Pending |
| [#24560](https://github.com/facebookresearch/atlas-lean/pull/24560) | Bivariant coefficient and obstruction comparisons for Ext-image cokernels | `f142ae090773f429c6667c861760886155a095e5` | Open Draft | Pending |
| [#24562](https://github.com/facebookresearch/atlas-lean/pull/24562) | Ext coefficient windows and native snake obstructions | `de510f40659d6f3b9c6d9ea38870354be2e57102` | Open Draft | Pending |
| [#24621](https://github.com/facebookresearch/atlas-lean/pull/24621) | General outgoing-boundary images and coefficient comparisons | `8b1ebdecb67d53537b86b84ce5d85f7ca174f29a` | Open Draft | Pending |
| [#24622](https://github.com/facebookresearch/atlas-lean/pull/24622) | Cartan–Eilenberg comparison homotopies and the resolution functor | `63932edc54602248367eff777e409d2d4f387bb8` | Open Draft | Pending |
| [#24623](https://github.com/facebookresearch/atlas-lean/pull/24623) | Comonoid transport, unshuffle and tensor coordinates | `4424d2b702ba127264b3c9ec7907e53a0829065d` | Open Draft | Pending |
| [#24636](https://github.com/facebookresearch/atlas-lean/pull/24636) | Add canonical sequential Milnor sequences and split-transition clients | `89f8e392a77b15d1bba9a5f8e13c21965973fda6` | Open Draft | Pending |
| [#11388](https://github.com/facebookresearch/atlas-lean/pull/11388) | Triangular associated-graded maps and signed exterior coordinates | `f07792789e3c98c9265ac62a06fc0e01d900c6d1` | Open Draft | Pending |
| [#11417](https://github.com/facebookresearch/atlas-lean/pull/11417) | Eulerian convolution actions and scalar-extension coordinates | `2b5627810cadee0934c9ffda4acc2d9153357566` | Open Draft | Pending |
| [#11620](https://github.com/facebookresearch/atlas-lean/pull/11620) | Split homology and tensor transport across universes | `63de56ebd7079d7a8360f9adf734d59809769af8` | Open Ready | Pending |

The finite cyclic-group periodic coefficient comparisons in #24543 concern group cohomology. Mixed-complex SBI in #24526 concerns cyclic homology; these provide different interfaces. Countable holim/Milnor sources #24556 and #24636 supply the tower specialization, while the Roos targets retain arbitrary small diagrams.

The exterior and tensor transport interfaces in #11620 and #24623 have overlapping historical sources. Their source owners and native adaptations must be reconciled before reuse; this table assigns neither duplicate theorem credit nor compiled acceptance.

## Source 24516

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/ade5e699baad550300efdcddbc551860b1225ec9/MathlibExt/Algebra/Homology/CartanEilenberg/FunctorialInjectiveResolution.lean)

### Cartan–Eilenberg resolutions from exact functorial injective steps

Apply the exact functors in a functorial injective resolution to every term
of an integer cochain complex. The resulting bicomplex resolves both its
horizontal boundaries and homology. The construction below records the
actual opposite bicomplex, its augmentation, and the two native resolution
augmentations on the full integer grid.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24521

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/55d2356a07748aa8855cb7179be14aa2e9e01f21/MathlibExt/Algebra/Category/ModuleCat/ConcreteCokernelNaturality.lean)

### Actual maps between concrete coefficient cokernels

A commuting coefficient square induces a map between the native range
quotients. It is constructed with the native cokernel cofork's universal
property. The original quotient projections determine its coordinates,
identity and composition. No invertibility of either coefficient map is
required; the scalar and module universes remain independent.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24526

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/db3fd138834ec46787ff37d7a85512d822a5018b/MathlibExt/Algebra/Homology/MixedComplex/Coefficients.lean)

### Coefficients in mixed complexes and SBI sequences

Tensoring with a module gives an additive functor on mixed complexes. Both coefficient maps
and mixed-complex maps act naturally, including on the Connes operator. The coefficient
modules, mixed-complex terms, and ring have independent universes.

The existing Connes construction gives the SBI sequence of the tensor complex for every
coefficient module. No identification of tensor products of homology with homology of tensor
products is used. The cycle formulas below describe the actual maps on these tensor complexes.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24531

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/37f80d7cb670167f9ea963ffe91b8e5b1fc9d2cf/MathlibExt/Algebra/Homology/Hochschild/SymmetricNormalizationNaturality.lean)

### Naturality of the symmetric Hochschild normalization section

Let k be a commutative ring, A and B commutative k-algebras, and M and N compatible
coefficient modules. A unital algebra map g and a k-linear map f satisfying
f(a · m) = g(a) · f(m) induce the existing raw and normalized coefficient maps.
The Dold–Kan projector, its homotopy components, and its section commute with these maps.
The section square is strict: it follows from projector naturality and the surjectivity
of factorwise normalization, without choosing a splitting of A → A/(k · 1).

The final constructions admit independently sized coefficient modules. They lift the
coefficients to a common carrier height and reuse the existing simplicial coefficient map.
No flatness or projectivity hypothesis is required.

For Hochschild normalization and its natural contracting homotopy, see J.-L. Loday,
*Cyclic Homology*, second edition, §1.1.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24535

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/c84f303232bff873b756e5f7fee149a9a7031e42/MathlibExt/Algebra/Homology/HomotopyCategory/MappingConeSquareCoherence.lean)

### Higher coherence for mapping-cone square maps

Homotopies of the side maps and a degree-minus-two cochain satisfying the
required boundary equation compare two homotopy squares. This coherence
defines a homotopy between the induced cone maps, hence equal maps on homology.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24543

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/971b228fd86cc63b218f137c6bc3bb350ae3121c/MathlibExt/RepresentationTheory/Homological/GroupCohomology/FiniteCyclicConnectingPeriodicity.lean)

### Connecting homomorphisms and positive cyclic periodicity

The coefficient lift formula computes the same connecting class in every
degree of a fixed positive parity. The class projections are surjective, so
the connecting homomorphisms commute with the two-degree periodicity
isomorphisms. A regular middle coefficient has vanishing positive cohomology
and consequently gives connecting isomorphisms for dimension shifting.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24556

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/610aa183cf1c876022687ccdb865f9ed3f494461/MathlibExt/Algebra/Homology/SequentialHomotopyLimitCoefficients.lean)

### Coefficient transport of the actual tower homotopy limit

The existing product comparison square for D_A gives a native cone map.
Together with the additive cone isomorphism and the native shift
comparison, it maps Φ(holim A) to holim(ΦA). Only preservation of the
particular tower product is used for an isomorphism conclusion.

SequentialFunctorComparison is a shared tracked source interface; its
Atlas-public qualification is recorded separately in the source packet.
No right-derived-limit comparison is assumed or duplicated here.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24560

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/f142ae090773f429c6667c861760886155a095e5/MathlibExt/CategoryTheory/Abelian/Ext/FunctorImageCokernelBivariant.lean)

### Bivariant coefficient maps on mixed Ext-image quotients

Changing the source and target coefficients gives bivariant maps of mixed
Ext-image cokernel families. Their composition and interchange laws follow
from Yoneda composition and naturality of the coefficient components.
Universal readers compute the maps by the corresponding precomposition and
postcomposition formulas.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24562

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/de510f40659d6f3b9c6d9ea38870354be2e57102/MathlibExt/CategoryTheory/Abelian/Ext/ProjectiveSourceCoefficientWindow.lean)

### Exact coefficient quotient windows for a projective source

For an actual projective source object, every positive source Ext group is
zero. Its coefficient image is therefore zero in positive degrees, and the
mixed quotient has canonical target-Ext coordinates. Native Ext exactness
then proves both boundary exactness statements. The degree-zero middle
statement uses the earned native snake input.

Together these give exact five-arrow windows in every degree. They do not
assert that the initial degree-zero quotient map is monic, and do not make
the quotient into an unconditional delta functor. Neither `F X` nor the
target coefficient objects are assumed projective or injective.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24621

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/8b1ebdecb67d53537b86b84ce5d85f7ca174f29a/MathlibExt/Algebra/Homology/BoundaryCoefficientImages.lean)

### Coefficient comparisons for the actual outgoing images

The comparison from the image of a mapped differential into the mapped original
image needs preservation of its mono inclusion. It becomes an isomorphism when
the mapped image projection is also epi. Both maps are constructed from native
image factorizations, rather than supplied as coefficient comparison outcomes.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24622

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/63932edc54602248367eff777e409d2d4f387bb8/MathlibExt/Algebra/Homology/CartanEilenberg/ComparisonHomotopy.lean)

### Homotopy uniqueness of Cartan–Eilenberg comparisons

Let C be abelian and let P,Q be Cartan–Eilenberg resolutions over a chain map g : L → L′. Any
two comparisons over g admit compatible homotopies on their boundary, homology, cycle and term
resolution maps. Compatibility with the two horseshoe rows assembles these into a bicomplex
homotopy in resolution degree, whose components are chain maps in original degree.

Consequently the comparison determines a canonical homotopy-category morphism. Two resolutions
of the same complex give homotopy-equivalent bicomplexes. If every object of C has a projective
resolution, choosing Cartan–Eilenberg resolutions gives a functor from nonnegative complexes to
the homotopy category of chain complexes of chain complexes.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24623

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/4424d2b702ba127264b3c9ec7907e53a0829065d/MathlibExt/LinearAlgebra/ExteriorPower/UnshuffleCoproduct.lean)

### Unshuffle components of the exterior coproduct

For `E=ExteriorAlgebra R M`, the coproduct of a word `w : Fin N → M` expands over all subsets
`s ⊆ Fin N`. The term for `s` sends its selected vectors to the first exterior factor and its
complement to the second, retaining word order and the graded tensor signs.

When `N=p+q`, a subset of cardinality `p` gives the matching signed two-block tensor under
bidegree projection; the other subsets project to zero. Thus `(π_p ⊗ π_q) ∘ Δ` restricted to
`Λ^(p+q)_R M` is the full unshuffle map. Both empty blocks are included.

References: Bourbaki, *Algebra*, Chapter III; Loday, *Cyclic Homology*, Section 4.5.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 24636

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/89f8e392a77b15d1bba9a5f8e13c21965973fda6/MathlibExt/Algebra/Homology/SequentialMilnor.lean)

### Milnor short exact sequences for inverse towers of complexes

This file constructs the canonical Milnor short exact sequence associated to
an inverse tower of homological complexes.  Its input is the exactness of the
standard product difference on the tower of complexes.  Its endpoints are the
concrete sequential `lim¹` of the next homology tower and the inverse limit
of the current homology tower.

The construction uses the short exact product-difference sequence of
complexes, Mathlib's long homology sequence, and the canonical comparison
between homology of an exact countable product and the product of homologies.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 11388

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/f07792789e3c98c9265ac62a06fc0e01d900c6d1/MathlibExt/LinearAlgebra/ExteriorPower/ProductFiltration/AssociatedGradedMap.lean)

### Associated-graded maps of first-summand-preserving exterior operators

Let f : M × N →ₗ[R] M' × N' be a linear map over a commutative ring, with a map a : M →ₗ[R] M'
satisfying f ∘ inl = inl' ∘ a. Put b = snd' ∘ f ∘ inr : N →ₗ[R] N'. The exterior map ⋀^m f
preserves every mixed-weight stage F_m^q and therefore induces a map of its adjacent-stage
quotient.

For q ≤ m, the quotient coordinate of this map is TensorProduct.map (⋀^q a) (⋀^(m−q) b). The
component of f from N into M' contributes only in higher first weight and vanishes modulo
F_m^(q+1). This description holds for arbitrary modules and is compatible with identities and
composition.

See Bourbaki, *Algebra*, Chapter III, for exterior powers of direct sums.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 11417

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/2b5627810cadee0934c9ffda4acc2d9153357566/MathlibExt/Combinatorics/Perm/EulerianProjectors.lean)

### Orthogonal Eulerian coefficient elements

In `ℚ[S_n]`, the coefficient elements `ε_(n,i)` of the Eulerian family `Λ_n(t)=∑_(i=0)^n t^i
ε_(n,i)` sum to the unit. They are pairwise orthogonal idempotents: `ε_(n,i)ε_(n,j)=ε_(n,i)`
when `i=j` and zero otherwise.

Coefficients with `i>n` are zero. The orthogonality law holds for every natural `i,j`,
including the degree-zero family.

Reference: Loday, *Cyclic Homology*, Section 4.5.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

## Source 11620

[Representative module](https://github.com/facebookresearch/atlas-lean/blob/63de56ebd7079d7a8360f9adf734d59809769af8/MathlibExt/Algebra/Homology/LocallyFiniteSplitHomology.lean)

### Finite splitting formulas for coproducts of homology objects

Let C be an abelian category, K and F_j complexes of arbitrary common
shape, and i_j : F_j → K, p_j : K → F_j chain maps with
p_j i_j = id_(F_j) and p_k i_j = 0 for j ≠ k.
Fix a degree n and N ∈ ℕ with ∑_(j=0)^N (i_j)_n(p_j)_n = id_(K_n).
Cross vanishing and this completeness equation force the projections above N to vanish.

If the coproduct of the selected objects H_n(F_j) exists, their homology
inclusions give ⨁_j H_n(F_j) ≅ H_n(K). The inverse is the finite sum
∑_(j=0)^N ι_j ∘ H_n(p_j), and the forward map has components H_n(i_j).
The support and completeness conditions are needed only in the selected
degree n. No preservation-of-coproducts assumption for homology is
required, and all category and index universes remain independent.

This locator grounds the source interface. The full published batch retains its current source and contribution metadata; no fresh proof, case or legal audit is claimed here.

