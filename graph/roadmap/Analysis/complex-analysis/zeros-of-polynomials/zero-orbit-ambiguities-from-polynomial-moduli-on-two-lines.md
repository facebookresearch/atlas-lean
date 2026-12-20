# Zero-orbit ambiguities from polynomial moduli on two lines

Let $P$ be a complex polynomial. Observe its absolute value at every point of one nontrivial segment on each of two distinct intersecting lines, with the locations labeled. Call a complex polynomial $Q$ a partner if its two records agree with those of $P$. Count partners up to multiplication by a constant of modulus one. Translate the intersection to zero and rotate the first line to $\mathbb R$, by the same change of the input variable for $P$ and every candidate, so that the other is $e^{i\theta}\mathbb R$, $0<\theta<\pi$. The segments need not contain zero or meet each other.

If $\theta/\pi$ is irrational, the data determine $P$ up to phase. Suppose instead $\theta/\pi=p/q$ in lowest terms. For $P\ne0$, let $m(z)$ denote the multiplicity of its zero at $z$, zero if it does not vanish there. Partition the nonzero plane into orbits under $Rz=e^{2i\theta}z$. Each has $q$ points; write $\overline O=\{\bar z:z\in O\}$ and $a(O)=\min_{z\in O}m(z)$. The complete list of partners is as follows:

- Keep the multiplicity at zero and all multiplicities on every orbit with $O=\overline O$ unchanged.
- For each unordered pair $\{O,\overline O\}$ of distinct orbits, choose one orientation and an integer $k$ between $-a(O)$ and $a(\overline O)$ inclusive. Add $k$ to the multiplicity at **every** point of $O$, and subtract $k$ at every point of $\overline O$. Choices for different pairs are independent.
- Keep the modulus of the leading coefficient unchanged and give it any phase. No other freedom is possible.

Thus the number of phase classes for this particular polynomial is

$$
 \prod_{\{O,\overline O\},\ O\ne\overline O}\big(1+a(O)+a(\overline O)\big),
$$

where only factors different from one need be included. In particular a partly occupied orbit cannot supply a whole orbit of zeros for transfer. For a degree bound $d\ge0$, uniqueness for **every** polynomial of degree at most $d$ holds at a rational angle exactly when $d<q$. The maximum possible number of classes at that bound is $2^{\lfloor d/q\rfloor}$. The zero polynomial has just itself as partner.

For either angle type and a known degree bound $d\ge1$ on all candidates, the same conclusions hold with only $2d+1$ distinct samples on the first line and $2d-1$ distinct samples on the second line away from the intersection. This is a sufficient sampling count, not a claim of minimality. For $d=0$ one magnitude determines the constant up to phase.

## Depends on

- [Straight lines in the complex plane](../entire-functions/value-distribution-and-zeros/zeros-and-ones-of-entire-functions-on-lines/is-complex-line.md)
- [Phase retrieval problem and quotient metric](../../harmonic-analysis/phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Rouché's theorem on a disc](../cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)

## Related topics

- [Holomorphic phase retrieval via arithmetic progressions](../../harmonic-analysis/phase-retrieval/holomorphic-phase-retrieval-via-arithmetic-progressions.md): parallel-line uniqueness for spaces of entire functions containing exponentials; here two intersecting lines act on the zero divisor of a polynomial.

## Expansion

- For a polynomial $P$ and the line $e^{i\phi}\mathbb R$, $|P|^2$ on the line is the restriction of the polynomial $P(z)\overline{P(e^{2i\phi}\bar z)}$, whose zero multiplicity at $z$ is $m(z)+m(e^{2i\phi}\bar z)$.
- A nonzero complex polynomial is its leading coefficient times $\prod_\alpha(z-\alpha)^{m(\alpha)}$, its degree being the total multiplicity.

## Sources

- The main result is derived here.
