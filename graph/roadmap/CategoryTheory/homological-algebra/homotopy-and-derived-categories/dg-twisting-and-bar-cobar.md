# DG twisting cochains and bar–cobar comparison

Let R be a commutative ring and A an augmented differential graded R-algebra.
For the ordinary direct-sum bar–cobar correspondence, let C be a coaugmented
conilpotent differential graded R-coalgebra: for each element of its reduced
coalgebra, sufficiently long iterated reduced coproducts vanish. This hypothesis
is needed to reconstruct a bar map from a twisting cochain, before any homological
comparison theorem. Connectivity, tensor exactness, and the chosen totalization
supply further hypotheses for those comparison theorems.

A completed bar construction is a separate branch. It must specify its completed
tensor coalgebra, topology, continuous maps, and conditions making the reduced
coproduct and twisting formulas meaningful in that completion.

Use cohomological grading for twisting cochains. A homogeneous map f of degree m
sends Cᶦ to Aⁱ⁺ᵐ. For homogeneous x and y the tensor convention is

$$
(f\otimes g)(x\otimes y)=(-1)^{|g||x|}f(x)\otimes g(y).
$$

Convolution is the composite of the coproduct, this signed tensor map, and the
product. A twisting cochain τ has degree +1 and satisfies

$$
d\tau+\tau\star\tau=0,\qquad \tau\eta_C=0,\qquad \epsilon_A\tau=0.
$$

The last two equations express normalization. The Maurer–Cartan equation is an
additional condition: even in a zero-differential algebra, a degree-one value t
can have a nonzero square and produce a nonzero convolution residual.

## Expansion

### Mathematical dependency scaffold

1. Begin with the [signed tensor product of complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
   and the Hom differential. Use convolution associativity, unit laws, and its
   Leibniz identity with the tensor associators and interchange law.
2. Start from the ordinary direct-sum reduced tensor bar coalgebra and the
   cobar algebra on suspended generators. Use conilpotent coaugmented coalgebras
   for the ordinary adjunction. Retain augmentation and coaugmentation, internal
   and twisting differential terms, and the length filtration.
3. Characterize maps from ΩC to A and maps from C to BA through the same
   normalized Maurer–Cartan data. In reconstructing C → BA, the length-n component
   is obtained from the n-fold reduced coproduct and the twisting cochain.
   Conilpotence gives finite word-length support on each input. Any weaker
   substitute must prove that same local-finiteness conclusion for the specified
   maps; normalization and the Maurer–Cartan equation alone do not supply it.
4. Use suitable algebra and coalgebra models to compare the unit and counit with
   quasi-isomorphisms. Tensor preservation must follow from the models' genuine
   projectivity or flatness conditions.
5. Develop the complete filtered case through a separately defined completed
   tensor coalgebra and continuous reconstruction maps. Prove the topology and
   convergence conditions needed by its formulas and homological comparisons;
   an infinite word-length series is not an element of the ordinary direct sum.

The completed branch uses [derived inverse-system comparisons](../resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/derived-inverse-systems-and-completion.md)
and [filtered convergence](../spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-convergence-comparisons.md).
Finite connective comparisons retain their own length-filtration argument.

### Unit and counit targets

The central morphisms are

$$
\Omega BA\longrightarrow A,\qquad C\longrightarrow B\Omega C.
$$

In the ordinary direct-sum adjunction, these are the counit at A and the unit at
conilpotent C. Their construction comes from the universal twisting maps.
Conilpotence ensures that the unit's reconstruction has finite word-length support.
Their naturality must hold for algebra maps, conilpotent coalgebra maps, and
compatible scalar maps before any quasi-isomorphism assertion is made.

The support condition is independent of the Maurer–Cartan equation. For example,
let k be a field, C = k·1 ⊕ k·g with both 1 and g grouplike, and
A = k ⊕ k·t with |t| = 1 and t² = 0. Give both objects zero differentials,
coaugment C by 1, and augment A by sending t to zero. The normalized map
τ(1) = 0, τ(g−1) = t satisfies the Maurer–Cartan equation because t² = 0,
while Δ̄(g−1) = (g−1) ⊗ (g−1). Its bar reconstruction therefore has the
suspended pure tensor (st)^{⊗n} in every positive length. Each is nonzero over k:
it is a tensor power of the basis vector st. Such a value is not in the ordinary
direct-sum tensor coalgebra. A completed reconstruction requires its separate
continuous construction and hypotheses.

A first comparison theorem should choose connective models whose reduced terms
have the degree bounds and tensor exactness needed by the length filtration.
Identify the associated graded maps and show how their comparison implies the
claim for the original unit or counit. Conilpotence supplies finite reduced
coproduct expansions on individual coalgebra elements.

For complete filtered objects, specify a separated, exhaustive filtration, its
compatibility with multiplication or comultiplication, and the topology used by
the twisting differential. Prove the completion comparison and the convergence
conditions needed to recover homology. Completeness of an object alone does not
identify homology of its completed total with a limit of homology groups.

### Coherence and applications

Changing an algebra or coalgebra model should induce the same comparison after
passing to the derived object. Composition of scalar maps, adjunction units, and
counits must agree with the corresponding composite construction. A chain
homotopy should retain its actual augmentation or coaugmentation compatibility.

Twisted tensor products provide a concrete application. Their differential uses
τ and the actual module and comodule structures. Show that the differential
squares to zero by the Maurer–Cartan equation and characterize its maps under
coefficient changes. Acyclic twisting criteria then become computation theorems
with stated tensor and connectivity hypotheses.

### Exit criteria

- The ordinary Hom correspondence, universal twisting maps, unit, and counit
  have explicit generator and summand formulas with a single coherent grading
  convention. Conilpotence, or a proved local-finiteness substitute for the
  specified reconstruction, is a construction hypothesis already at this stage.
- The twisting differential squares to zero through the actual Maurer–Cartan
  equation, and normalization is recorded separately.
- Each connective comparison theorem states its exact degree and tensor
  hypotheses and proves the unit or counit itself is a quasi-isomorphism.
- The completed branch specifies its completed tensor coalgebra and continuous
  maps before proving its limit, filtration, and homology-comparison conditions.
- Naturality covers nonidentity algebra, coalgebra, and coefficient maps;
  examples retain odd-degree signs and a generator with nonzero square.

## Depends on

- [The derived category for derived comparisons](derived-category-of-an-abelian-category/derived-category.md)
- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [Tensor product of complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [Maps of Hom complexes](../complexes-and-homology/hom-complexes-and-coefficients/maps-of-hom-complexes/map.md)

## Proof depends on

- [Homotopy equivalence](homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [Exact couples for length filtrations](../spectral-sequences/exact-couples.md)
- [Unbounded replacement methods](derived-category-of-an-abelian-category/unbounded-resolution-methods.md)
- [Derived inverse systems for the completed branch](../resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/derived-inverse-systems-and-completion.md)
- [Convergence comparison for the completed branch](../spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-convergence-comparisons.md)

## Sources

- Jean-Louis Loday and Bruno Vallette, *Algebraic Operads*, Springer, 2012, [book](https://doi.org/10.1007/978-3-642-30362-3), “Twisting Morphisms.”
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Simplicial Methods in Homological Algebra” and “The Derived Category”.
