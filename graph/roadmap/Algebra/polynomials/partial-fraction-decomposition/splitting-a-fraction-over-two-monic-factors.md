# Splitting a fraction over two monic factors

Let $R$ be a commutative ring with identity and let $L$ be a field containing
$R[t]$ via an injective unital ring homomorphism. Identify polynomials with their
images in $L$. Let $A,B\in R[t]$ be monic and coprime, meaning that
$SA+TB=1$ for some $S,T\in R[t]$.

For every $F\in R[t]$ there are $P,U,V\in R[t]$ with

$$
\frac{F}{AB}=P+\frac{U}{A}+\frac{V}{B}\quad\text{in }L,
\qquad \deg U<\deg A,\qquad \deg V<\deg B.
$$

Here $\deg 0=-\infty$. A factor equal to $1$ forces its numerator to be zero.

## Sources

- Mathlib, [`Polynomial.div_eq_quo_add_rem_div_add_rem_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L473-L484).
