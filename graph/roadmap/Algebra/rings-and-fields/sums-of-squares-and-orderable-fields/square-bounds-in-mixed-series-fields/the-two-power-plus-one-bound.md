# A Pythagoras bound for finite extensions of mixed series fields

For a field $M$, its **Pythagoras number** $p(M)$ is the least positive integer $d$ such that every element of $M$ representable as a finite sum of squares in $M$ is representable by at most $d$ squares in $M$. If there is no finite bound, set $p(M)=\infty$. Using exactly $d$ squares instead gives the same condition, since zero squares may be appended.

**Theorem (Becher–Zaninelli, Theorem 1.2).** Let $K$ be a field, let $X$ be an indeterminate, and fix an integer $n\ge1$. Suppose that

$$
p(E)\le 2^n\qquad\text{for every finite field extension }E/K(X).
$$

For any integer $r\ge0$, put $L_0=K$ and $L_j=L_{j-1}((t_j))$ for $1\le j\le r$. Write $L=L_r$. If $F$ is any finite extension of $\operatorname{Frac}(L[[t_{r+1},t_{r+2}]])$, then

$$
p(F)\le 2^n+1.
$$

When $r=0$, the ring in the last step is $K[[t_1,t_2]]$. For every $r$, the last two indeterminates enter together, not as two further one-variable Laurent series extensions. The conclusion is an upper bound for lengths of square representations, not a claim that the bound is attained.

## Depends on

- [Finite sums of squares](../sum-of-squares.md) specifies which elements are counted: the hypothesis and conclusion bound the lengths of representations of those elements only.
- $K(X)$ is the field of fractions of the polynomial ring in [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with coefficients in $K$. In both quantifiers, a finite extension means that the larger field is a [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over the indicated smaller field.
- In $L_{j-1}((t_j))$ the exponents of $t_j$ with nonzero coefficient are integers bounded below, and the coefficients belong to $L_{j-1}$. In the final power series ring the exponents are pairs of nonnegative integers, with coefficients in $L$. Apply [Fraction classes of an integral domain form a field](../../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) to this bivariate ring: a denominator can be any nonzero series in it.

## Proof depends on


- A one-variable function field over $K$ has [Transcendence degree](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md) one and finitely many field generators over $K$, so it is finite over a rational function subfield; Example 4.4 therefore gives the authors’ auxiliary $\mathcal P_{n-1}$ condition on $K$ from the uniform hypothesis.
- Theorem 4.7 passes the same $\mathcal P_{n-1}$ condition from a field to its Laurent series field in one variable, so it holds for $L$ after $r$ steps.
- Theorem 5.10 gives the bound for finite extensions of the two-variable power series fraction field over $L$, as applied in Corollary 5.11 with its index set to $n-1$.
- [The P_m condition on a field](pn-field.md)
- [A uniform square bound implies the P_m condition](uniform-bound-implies-pn.md)

## Expansion

First, pass from the uniform bound on finite extensions of $K(X)$ to the bound on all one-variable function fields over $K$: choose a transcendence basis consisting of one element and use finite field generation to make the resulting algebraic extension finite. Example 4.4 then gives the $\mathcal P_{n-1}$ condition.

Next, use Theorem 4.7 to preserve $\mathcal P_{n-1}$ under one passage from a field $A$ to $A((t))$, then iterate $r$ times, with no passage if $r=0$. Each passage uses one variable and allows integer exponents bounded below. The final construction instead forms a single power series ring in two variables with nonnegative exponent pairs, then takes its fraction field before passing to a finite extension.

For this last step, Theorem 5.10 with index $n-1$ requires Proposition 5.9 to show that the discrete valuations whose completions have Pythagoras number greater than $2^n$ form a finite set and have nonruled one-variable residue fields. This uses Propositions 5.5, 5.7, and 5.8, including resolution of singularities for surfaces. In characteristic zero, the local–global principle of Harbater–Hartmann–Krashen (Corollary 4.7 of their paper cited as reference [11]) gives the bound $2^n$ when the exceptional set is empty. For a nonempty exceptional set, Corollary 3.10 turns the local–global principle into a residue test for unit sums of squares. The comparison with completions in Proposition 3.9 uses the Approximation Theorem for independent discrete valuations, the unique extension of each valuation to its completion, henselianity of the completion, and Proposition 2.2(c) and (e). The nonempty case also uses the $\mathcal P_{n-1}$ condition and Example 3.3 to obtain effective residue fields, Theorem 3.8 to pass effectiveness to the field, and Proposition 3.4 to deduce the bound $2^n+1$. In positive characteristic, Theorem 5.10 instead uses the direct bound $p(F)\le3$.

## Related results

- [The Pythagoras number of a one-variable Laurent series field](https://github.com/facebookresearch/atlas-lean/blob/9d0e435cba16cd92eb4ad2edb0335357c3f86d3b/graph/roadmap/Algebra/rings-and-fields/levels-and-pythagoras-numbers/laurent-series.md) (#34915) concerns a single Laurent series variable, not finite extensions after taking bivariate fractions.
- [Bounds on sums of squares over real power series fraction fields](https://github.com/facebookresearch/atlas-lean/blob/b996d50843c1dece3e8fa561ca7ad801f1b0f764/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/square-bounds-for-real-power-series-fraction-fields.md) concerns a power series ring over $\mathbb R$; its bound for nonreal finite extensions concerns representations of $-1$, rather than all sums of squares in such extensions.

## Sources

- Karim Johannes Becher and Marco Zaninelli, *Bounding the Pythagoras number of a field by $2^n+1$*, *Journal of Pure and Applied Algebra* **228** (2024), no. 6, article 107573. DOI: `10.1016/j.jpaa.2023.107573`; Zbl 1544.11039. Locators for [arXiv:2210.02384v2](https://arxiv.org/pdf/2210.02384v2): pp. 1–3 for sums of squares, the Pythagoras number and one-variable function fields; Theorem 1.2 on p. 4; Example 4.4 on p. 13, Theorem 4.7 on p. 14, and Theorem 5.10 and Corollary 5.11 on p. 19.
