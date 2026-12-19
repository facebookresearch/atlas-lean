# The exact discriminant of an iterated polynomial fiber

Let $K$ be a field, let $\varphi\in K[X]$ have degree $d\ge2$ and leading coefficient $a$, and suppose the image of $d$ in $K$ is nonzero. For $n\ge1$ let $\Phi_n(X,t)=\varphi^{\circ n}(X)-t$ with $t$ an indeterminate. Then

$$\operatorname{disc}_X(\Phi_n)=(-1)^{(d^n-1)(d^n-2)/2}\,d^{n d^n}\,a^{(d^n-1)^2/(d-1)}\prod_{\beta\in B_{\varphi^{\circ n}}}(t-\beta)^{M_\beta(\varphi^{\circ n})}.$$

Here $M_\beta(\varphi^{\circ n})$ uses the multiplicities of roots of the derivative of the **iterate** over $\beta$. It is not the number of appearances of $\beta$ in a list of forward images. The exponents in the scalar are integers; no assumption that $a=1$ is made.

## Depends on

- [Fibers of a composition iterate](iterate-fibers.md)
- [Adding derivative-root multiplicities above one critical value](critical-value-weights.md)
- [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the characteristic of a field as a ring with identity.

## Proof depends on

- [The discriminant of a polynomial fiber by critical values](fiber-discriminant.md)
- [Degree and leading coefficient of the iterated map](iterate-leading-term.md)

## Expansion

Substitute the degree and leading coefficient of the iterate into (3.3) and retain the weights of its derivative, as in Aitken–Hajir–Maire, Proposition 3.2, p. 866.

## Related results

- [Evaluation at the roots of a split polynomial computes the resultant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md)

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), §3, Proposition 3.2, (3.5) and its proof, p. 866; the extension to fields in which the degree is nonzero is specified at the start of §3, p. 865.
