# Polynomial invertibility of rank-one Keller maps

Let $K$ be a field of characteristic zero, let $n\geq 1$, and take $H\in K[x_1,\ldots,x_n]^n$. Write $x=(x_1,\ldots,x_n)$ and $F(x)=x+H(x)$. Suppose that $F$ is a Keller map: $\det JF$ is a nonzero constant in $K$. Assume that $JH$, the formal Jacobian of $H$, has rank exactly one over $K(x_1,\ldots,x_n)$.

Then $F$ has a polynomial inverse over $K$. Under the same hypotheses, the following implications hold:

$$
\begin{aligned}
&\text{no component of }H\text{ contains a term of total degree one}\\
&\qquad\Longrightarrow\quad \det JF=1\\
&\qquad\Longrightarrow\quad JH(x)\,JH(y)=0.
\end{aligned}
$$

Here $y$ is a new tuple of $n$ indeterminates; the final equality is an identity of matrices over $K[x_1,\ldots,x_n,y_1,\ldots,y_n]$. Polynomial invertibility does not require the first condition in the display.

## Depends on

- [Field](../../../rings-and-fields/field.md) and [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md), here for tuples of polynomials over a field of characteristic zero.
- [Jacobian matrix of a regular function](../../polynomial-maps-between-affine-spaces/jacobian.md) and [Jacobian determinant of a polynomial endomorphism](../jacobian-det.md), for $JH$ and the Keller condition on $F$.
- [Ideal of 2-minors of a matrix](../../../../RingTheory/ideals-and-constructions/initial-ideals-of-determinantal-ideals/two-minors-ideal.md), for the minors in the rank-one hypothesis: the matrix is nonzero and all its two-row, two-column minors vanish.
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for a polynomial inverse on both sides.

## Proof depends on

- Formanek's common-polynomial lemma, as used by de Bondt at the start of the proof of Theorem 4.2 (v3, p. 12): each component of $H$ lies in $K[p]$ for a single polynomial $p$.
- [Gaussian elimination as a product of row operations](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-gauss-elimination-op-list.md): de Bondt (v3, p. 12) applies this to the coefficient rows of the $H_i$ in powers of $p$ to choose $T\in\mathrm{GL}_n(K)$ such that the constant components of $T^{-1}H(Tx)$ come first and the remaining components have strictly increasing positive degrees.
- De Bondt, proof of Theorem 4.2 (v3, pp. 12–13): in suitable linear coordinates the rank condition gives $\det JF-1=\operatorname{tr}JH$; the degree comparison puts the map in triangular form, with invertible constant diagonal coefficients.
- [Block triangular form from a product of polynomial Jacobians](block-triangular-form.md), used at length two in the proof of Theorem 4.2 to obtain the product identity in the zero-block case (v3, p. 12).

## Expansion

Formalize the polynomial inverse and the two implications of Theorem 4.2.

## Sources

- Michiel de Bondt, [*The strong nilpotency index of a matrix*](https://doi.org/10.1080/03081087.2013.784282), *Linear and Multilinear Algebra* **62** (2014), no. 4. Locators for [arXiv:1203.6615v3](https://arxiv.org/abs/1203.6615v3): Theorem 4.2 and proof, pp. 12–13. Immediately before the theorem, de Bondt credits Formanek with the implication from determinant one to the two-Jacobian identity in the case where $H$ has no linear terms.
