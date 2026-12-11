# Critical values and discriminants of iterated polynomial fibers

For a polynomial $\psi$, which values of $t$ make $\psi(X)-t$ have a repeated root? A root of the derivative supplies a critical point; evaluating the polynomial there supplies the corresponding critical value. When the degree is nonzero in the field, the discriminant in $X$ factors in the parameter $t$ by those values. The exponent adds the derivative-root multiplicities above each value. Applying the formula to a composition iterate changes both its scalar factor and its weights.

## One polynomial and its fibers

- [Critical points and critical values of a polynomial](critical-values.md)
- [Adding derivative-root multiplicities above one critical value](critical-value-weights.md)
- [Which fibers of a polynomial have a repeated root?](repeated-root-fibers.md)
- [The discriminant of a polynomial fiber by critical values](fiber-discriminant.md)

## Composition iterates

- [Fibers of a composition iterate](iterate-fibers.md)
- [Degree and leading coefficient of the iterated map](iterate-leading-term.md)
- [Critical values of an iterate as a union of images](iterated-values.md)
- [The exact discriminant of an iterated polynomial fiber](iterated-discriminant.md)

## Related results

- [Double root criterion](../eval-and-derivative-eval-eq-zero-iff.md) tests a specified input for a repeated root, while the critical-value set records the corresponding outputs.
- [Evaluation at the roots of a split polynomial computes the resultant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md) and [The sign when the arguments of a resultant are exchanged](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-two-polynomials.md) give the two resultant identities used in the discriminant calculation.

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), (1.1)–(1.2) and the critical-value union, pp. 856–857; §2.1, (2.1)–(2.3), pp. 859–860; §3, Propositions 3.1–3.2, (3.1)–(3.5), pp. 865–866.
