# Homological Algebra

This subject collects chain and cochain complexes, homology and exact sequences, projective and injective resolutions, and derived functors such as Ext and Tor. For homotopy categories and localization at quasi-isomorphisms, take the [categorical route](../CategoryTheory/homological-algebra/README.md).

## From complexes to homology

In a chain complex the differential lowers degree; in a [cochain complex](complexes-and-homology/cochain-complex.md) it raises degree. Its square being zero makes every boundary a cycle. Homology is the quotient of cycles by boundaries, not the kernel of the differential alone. A quasi-isomorphism induces isomorphisms on homology; it need not be an isomorphism of complexes. Start with [Complexes and homology](complexes-and-homology/README.md) and the [long exact homology sequence](complexes-and-homology/long-exact-homology-sequence.md), which relates the homology groups of a short exact sequence of complexes.

## From resolutions to derived functors

A projective resolution of a module $M$ is a nonnegatively graded complex of projective modules $P_\bullet$ with an augmentation $P_0\to M$ inducing $H_0(P_\bullet)\cong M$, and with vanishing higher homology. Module categories have enough projectives. Applying a covariant right-exact additive functor to $P_\bullet$ and taking homology computes its left derived functors. Dually, injective resolutions compute the right derived functors of a covariant left-exact additive functor when its source has enough injectives. Always specify the variable and its variance; see [Resolutions and derived functors](resolutions-and-derived-functors/README.md).

## One resolution, two computations

For an integer $n\ge 2$, the sequence $0\to\mathbb Z\xrightarrow{\cdot n}\mathbb Z\to\mathbb Z/n\to 0$ gives a projective resolution of $\mathbb Z/n$. In both computations use the two projective terms, in degrees one and zero, without the augmentation. For $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/n,\mathbb Z)$ in the first variable, applying $\operatorname{Hom}_{\mathbb Z}(-,\mathbb Z)$ reverses the arrows and gives a cochain complex whose differential is multiplication by $n$. Degree-one cohomology is its cokernel, $\mathbb Z/n$. For $\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/n,\mathbb Z/n)$, tensor the same projective terms with $\mathbb Z/n$: multiplication by $n$ is now zero, so degree-one homology is its kernel, $\mathbb Z/n$. The outputs happen to agree here, but they arise from different complexes. Continue to [Ext and its computation by resolutions](resolutions-and-derived-functors/ext-groups-and-their-computation-by-resolutions/README.md) and [classification of extensions by Ext¹](resolutions-and-derived-functors/classification-of-short-exact-extensions-by-ext/README.md).

## Sources

Charles A. Weibel, [*An Introduction to Homological Algebra*](https://www.cambridge.org/core/books/an-introduction-to-homological-algebra/AAA3F16482097015CD12D4376D505282), Chapters 1–3 for complexes, derived functors, and Tor and Ext. See also the Stacks Project chapters on [Homological Algebra](https://stacks.math.columbia.edu/tag/00ZU) and [Derived Categories](https://stacks.math.columbia.edu/tag/05QI).

## Contents

- [Complexes and homology](complexes-and-homology/README.md)
- [Resolutions and derived functors](resolutions-and-derived-functors/README.md)
