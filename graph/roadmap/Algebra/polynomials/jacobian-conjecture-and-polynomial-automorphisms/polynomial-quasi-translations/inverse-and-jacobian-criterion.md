# A Jacobian criterion for polynomial quasi-translations

Let $A$ be a commutative ring containing $\mathbb Q$, let $n\ge 1$, and write $x=(x_1,\ldots,x_n)^{\mathsf T}$. Fix a column $H=(H_1,\ldots,H_n)^{\mathsf T}$ with entries in $A[x]=A[x_1,\ldots,x_n]$. The polynomial map $F(x)=x+H(x)$ is called a **quasi-translation** when its inverse under polynomial composition is $x\mapsto x-H(x)$.

Let $t$ be a new indeterminate. Write $JH$ for the matrix whose $(i,j)$ entry is $\partial H_i/\partial x_j$. The following are equivalent:

1. $F$ is a quasi-translation.
2. $H(x+tH(x))=H(x)$ as columns of polynomials in $A[x,t]$.
3. $(JH(x))H(x)=0$ in $A[x]^n$; that is, for every $i$ the sum $\sum_{j=1}^n (\partial H_i/\partial x_j)H_j$ is zero.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md), with the additional hypothesis $\mathbb Q\subseteq A$.
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for polynomial maps and inverses under substitution.
- [Jacobian matrix of a regular function](../../polynomial-maps-between-affine-spaces/jacobian.md), for the row of partial derivatives of each component.

## Proof depends on

- De Bondt, Lemma 1.1 (v1, p. 3), passes from invariance under one step to invariance with indeterminate parameter. Its proof uses iteration and interpolation at distinct integers; their nonzero differences are units in $A$.
- [Pderiv aeval](../../derivations-of-polynomial-rings/mixed-partial-derivatives-of-polynomials/pderiv-aeval/pderiv-aeval.md), for differentiating a polynomial after substitution.
- De Bondt, Lemma 1.2 (v1, p. 4), uses the polynomial chain rule to pass from a vanishing directional derivative to the identity in $t$, assuming $(JH)H=0$. Apply it to the components of $H$.

## Expansion

Follow Proposition 1.3 (v1, pp. 4–5): compare coefficients of $t$ for the Jacobian condition and specialize the polynomial identities for the inverse condition.

## Related results

- [Jacobian determinant of a polynomial endomorphism](../jacobian-det.md), which uses the determinant rather than the matrix-vector product.

## Sources

- M. de Bondt, [*Quasi-translations and singular Hessians*](https://doi.org/10.4064/cm6915-3-2017), *Colloquium Mathematicum* **152** (2018), no. 2, 175–198. Locators refer to the author’s [arXiv:1501.05168v1](https://arxiv.org/pdf/1501.05168v1): §1, definition on p. 2 and Proposition 1.3(1)–(3) on pp. 4–5. De Bondt attributes the characterization by the Jacobian condition to P. Gordan and M. Nöther in the discussion of (1.3), p. 3.
