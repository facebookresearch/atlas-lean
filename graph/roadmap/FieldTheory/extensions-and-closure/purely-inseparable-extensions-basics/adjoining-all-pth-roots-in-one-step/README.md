# Adjoining all $p$th roots in one step

Keep the underlying field and change how the base maps to it. If $a$ belongs to the base, its copy is the chosen root; its image as a scalar is the $p$th power of that copy. This gives roots of every element of the original field at once. The construction concerns a single Frobenius step, not the direct limit over all steps. Throughout, $p$ denotes the exponential characteristic, so $p=1$ in characteristic zero.

## Two maps between the fields

- [The Frobenius structure map on a copy of the field](the-structure-map.md)
- [The root map is an isomorphism of the underlying fields](the-root-isomorphism.md)

## Powers and pure inseparability

- [Raising the chosen root to a power recovers the embedded element](power-of-a-root.md)
- [Every element has its $p$th power in the image of the base field](recovering-a-power-in-the-base.md)
- [The one-step root extension is purely inseparable](pure-inseparability.md)

## Related results

- [The elementwise power test for pure inseparability](https://github.com/facebookresearch/atlas-lean/blob/abbcccba682952433ab18b5a9b501ba9ac2ee2a1/graph/roadmap/FieldTheory/extensions-and-closure/purely-inseparable-extensions-basics/power-test.md)
- [One exponent for an entire algebra](https://github.com/facebookresearch/atlas-lean/blob/412418171b5e90be25d8a846718c6dc863f942cf/graph/roadmap/FieldTheory/extensions-and-closure/purely-inseparable-extensions-basics/elementwise-and-uniform-inseparability-exponents/one-exponent.md)
- [The perfect closure as a quotient of Frobenius stages](https://github.com/facebookresearch/atlas-lean/blob/5c28211b3eb3b2c30c5b0bf9f7d21ce0982f826f/graph/roadmap/FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-closures/frobenius-colimit.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.15, p. 39, for the meaning of pure inseparability in an algebraic field extension. This remark does not construct the one-step root field.
