# Polynomial invariants of a quasi-translation

Let $A$ be a commutative ring containing $\mathbb Q$, let $n\ge 1$, and let $H\in A[x_1,\ldots,x_n]^n$ be a column of polynomials. Suppose that $x\mapsto x+H(x)$ is a quasi-translation, so that $x\mapsto x-H(x)$ is its polynomial inverse. Write $A[x]=A[x_1,\ldots,x_n]$ and take a new indeterminate $t$.

For every $f\in A[x]$, the following are equivalent:

1. $f(x+H(x))=f(x)$ in $A[x]$.
2. $f(x+tH(x))=f(x)$ in $A[x,t]$.
3. $(Jf(x))H(x)=0$ in $A[x]$, where $Jf$ is the row of formal partial derivatives. Equivalently, $\sum_{i=1}^n H_i(x)\,\partial f/\partial x_i=0$.

The first condition says that $f$ is invariant under the given quasi-translation.

## Depends on

- [A Jacobian criterion for polynomial quasi-translations](inverse-and-jacobian-criterion.md), for the quasi-translation hypothesis and its equivalent conditions.
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for substitution in the scalar polynomial.
- [Jacobian matrix of a regular function](../../polynomial-maps-between-affine-spaces/jacobian.md), for the Jacobian of a single component.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), applied to the parameter $t$ with coefficient ring $A[x]$.

## Proof depends on

- [A Jacobian criterion for polynomial quasi-translations](inverse-and-jacobian-criterion.md), to obtain $(JH)H=0$ from the inverse hypothesis.
- De Bondt, Lemma 1.1 (v1, p. 3), passes from invariance under one step to invariance with indeterminate parameter. Its proof uses iteration and interpolation at distinct integers; their nonzero differences are units in $A$.
- De Bondt, Lemma 1.2 (v1, p. 4), uses the polynomial chain rule to pass from a vanishing directional derivative to the identity in $t$, assuming $(JH)H=0$.
- [Pderiv aeval](../../derivations-of-polynomial-rings/mixed-partial-derivatives-of-polynomials/pderiv-aeval/pderiv-aeval.md), for the substituted derivative in Lemma 1.2. In the parameter identity, the coefficient of $t$ gives $(Jf)H$, and setting $t=1$ gives invariance under $x+H$.

## Expansion

Use Lemmas 1.1–1.2 and the coefficient and specialization steps in the proof of (1.6) (v1, p. 4).

## Sources

- M. de Bondt, [*Quasi-translations and singular Hessians*](https://doi.org/10.4064/cm6915-3-2017), *Colloquium Mathematicum* **152** (2018), no. 2, 175–198. Locators refer to the author’s [arXiv:1501.05168v1](https://arxiv.org/pdf/1501.05168v1): §1, Proposition 1.3, equation (1.6) and its proof, p. 4; the definition of a quasi-translation is on p. 2.
