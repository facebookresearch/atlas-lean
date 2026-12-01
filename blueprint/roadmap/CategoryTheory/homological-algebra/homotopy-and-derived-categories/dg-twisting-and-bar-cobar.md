# DG twisting cochains and bar–cobar comparison

Let R be a commutative ring, A an augmented differential graded R-algebra, and C a
coaugmented differential graded R-coalgebra. The bar–cobar construction relates
these objects through twisting cochains and through the actual unit and counit of
an adjunction. Its homological comparison theorems depend on connectivity,
conilpotence, tensor exactness, and the totalization used.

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

1. Begin with the [signed tensor product of complexes](../complexes-and-homology/tensor-product-chain-complexes.md)
   and the Hom differential. Use convolution associativity, unit laws, and its
   Leibniz identity with the tensor associators and interchange law.
2. Start from the reduced bar coalgebra and the cobar algebra on their suspended
   generators. Retain augmentation and coaugmentation, internal and twisting
   differential terms, and the length filtration.
3. Use the raw adjunction and its universal twisting maps. Characterize maps
   from the cobar construction to A, and maps from C to the bar construction,
   through the same normalized Maurer–Cartan data.
4. Use suitable algebra and coalgebra models to compare the unit and counit with
   quasi-isomorphisms. Tensor preservation must follow from the models' genuine
   projectivity or flatness conditions.
5. Develop the complete filtered case through an explicit completion and its
   convergence theorem. The ordinary length argument and the complete argument
   have different totalization requirements.

The completed branch uses [derived inverse-system comparisons](../resolutions-and-derived-functors/derived-inverse-systems-and-completion.md)
and [filtered convergence](../spectral-sequences/filtered-convergence-comparisons.md).
Finite connective comparisons retain their own length-filtration argument.

### Unit and counit targets

The central morphisms are

$$
\Omega BA\longrightarrow A,\qquad C\longrightarrow B\Omega C.
$$

Their construction comes from the universal twisting maps. Their naturality must
hold for algebra maps, coalgebra maps, and compatible scalar maps before any
quasi-isomorphism assertion is made.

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

- The universal twisting maps, unit, and counit have explicit generator and
  summand formulas with a single coherent grading convention.
- The twisting differential squares to zero through the actual Maurer–Cartan
  equation, and normalization is recorded separately.
- Each connective comparison theorem states its exact degree and tensor
  hypotheses and proves the unit or counit itself is a quasi-isomorphism.
- The complete comparison proves its limit and filtration conditions and
  identifies the resulting map on homology.
- Naturality covers nonidentity algebra, coalgebra, and coefficient maps;
  examples retain odd-degree signs and a generator with nonzero square.

## Depends on

- [Derived categories of abelian categories](derived-category.md) for the derived comparisons
- [Tensor product of homological complexes](../complexes-and-homology/tensor-product-chain-complexes.md)
- [Maps of Hom complexes](../complexes-and-homology/maps-of-hom-complexes/README.md)

## Proof depends on

- [Homotopy and derived categories](README.md)
- [Resolutions and derived functors](../resolutions-and-derived-functors/README.md)
- [Spectral sequences](../spectral-sequences/README.md)
- [Derived inverse systems](../resolutions-and-derived-functors/derived-inverse-systems-and-completion.md), for the completed branch
- [Filtered convergence](../spectral-sequences/filtered-convergence-comparisons.md), for the completed branch

## Sources

- Jean-Louis Loday and Bruno Vallette, *Algebraic Operads*, Springer, 2012,
  [book](https://doi.org/10.1007/978-3-642-30362-3), Chapter 2.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  [book](https://doi.org/10.1017/CBO9781139644136), Chapters 8 and 10.
