# Hadamard's lemma

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object of $\mathcal E$ satisfying the
Kock–Lawvere axiom, with $2$ invertible as in Kock's §I.2, and equipped with a preorder $\leq$
compatible with its ring structure, satisfying the integration axiom. For all
$a,b\in R$, every map $f:[a,b]\to R$ and all $x,y\in[a,b]$,

$$
f(y)-f(x)=(y-x)\cdot\int_0^1f'\bigl(x+t\cdot(y-x)\bigr)\,dt.
$$

The integrand is defined because $[a,b]$ is convex.

## Depends on

- [The integration axiom](integration-axiom.md)
- [Closed intervals of the line](closed-interval.md)

## Proof depends on

- [Rules of differentiation](../../kock-lawvere-axiom/the-kock-lawvere-axiom/rules-of-differentiation.md)
- [The fundamental theorem of calculus](fundamental-theorem-of-calculus.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.13, Proposition 13.1 ("Hadamard's lemma") and its proof, which uses (13.3), the
  linearity of the integral and the chain rule of Theorem I.2.2. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
