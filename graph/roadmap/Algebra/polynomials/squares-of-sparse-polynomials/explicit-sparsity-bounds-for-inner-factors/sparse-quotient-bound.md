# Karolus's term bound for a quotient representing the inner polynomial of a sparse composition

For $A\in\mathbb C[x]$, let $\tau(A)$ count the exponents with nonzero coefficient, and let $\tau_+(A)$ count only the positive exponents among them. Thus a nonzero constant coefficient contributes to $\tau$ but not to $\tau_+$.

**Theorem (Karolus, Theorem 1).** Let $\ell\ge 1$ be an integer. Suppose that $f,g,h\in\mathbb C[x]$ are nonconstant, $f=g\circ h$, and $\tau_+(f)\le\ell$. Set

$$
B_1(\ell)=(4\ell)^{(2\ell)^{(3\ell)^{\ell+1}}}.
$$

There are polynomials $P,Q\in\mathbb C[x]$ with $Q\ne 0$ such that

$$
hQ=P,\qquad \tau(P)\le B_1(\ell),\qquad \tau(Q)\le B_1(\ell).
$$

The equality presents $h$ as $P/Q$ in $\mathbb C(x)$. It is the chosen numerator and denominator whose terms are counted separately; they need not be coprime. The theorem does not give this explicit bound for the expanded polynomial $h$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) describes a polynomial by its finitely supported coefficient function; here the coefficients belong to $\mathbb C$.
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md) specializes in one variable to substituting $h(x)$ for the argument of $g$.
- [Every element of the fraction field is a quotient of embedded elements](../../../rings-and-fields/integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md) explains quotient presentations, here for the domain $\mathbb C[x]$; the term bounds are the additional content.

## Proof depends on

- In the expansion recalled from Zannier, reverse $h$ by setting $y=1/x$ and multiplying $h(1/y)$ by $y^{\deg h}$, then truncate with an error of order at least $2\deg f$ in $y$ (see [Order of a formal power series](../../../../RingTheory/formal-power-series/units-order-and-completion/order-of-a-power-series.md); §2, pp. 3–4).
- Zannier's degree bound for the outer factor: if $g,h\in\mathbb C[x]$ are nonconstant and $\tau_+(g\circ h)\le\ell$, then $\deg g\le 2\ell(\ell-1)$ provided $h$ is not of the form $ax^m+b$ for an integer $m\ge 1$ (U. Zannier, Acta Arith. **127** (2007), 157–167, Theorem 1 (not read; unverified)). In the exceptional case take $P=h$ and $Q=1$ directly. Karolus uses the degree bound in §2 and in the proof of Lemma 1 to turn its estimates in $\deg g$ into estimates in $\ell$, as in $B_1(\ell)$ (§2–§3, pp. 3–7). The [stronger degree estimate for sparse compositions](../degree-bounds-for-sparse-polynomial-compositions/degree-bound.md) implies this bound.
- A function-field inequality of subspace-theorem type: Zannier's Proposition 1 in Invent. Math. **174** (2008), 127–138 (not read; unverified), which gives Karolus's inequality (2), the bound on the exponent $n_\ell$ used in the independent case (§2, pp. 3–4). No page states it yet; the number-field Schmidt subspace theorem is a different statement.
- The case $\ell=1$ of the induction, $B_1(1)\ge2$, is taken from Zannier's Proposition 2, as cited in §3, p. 5 (not read; unverified).
- Whether the truncations are linearly independent over $\mathbb C$, in the sense of a [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), only selects the case. In the independent case the number of terms is bounded by inequality (2) together with Lemma 1, which bounds ratios of exponents (§3, pp. 4–5).
- At a dependent truncation the reversed polynomial is a sum of monomials times powers of an auxiliary polynomial; a power of that polynomial has fewer positive-degree terms than the original input, so induction supplies a quotient for it (§3, pp. 5–6).
- Putting these powers over a common denominator bounds its support and the numerator's support separately, and estimating the resulting recurrence yields $B_1(\ell)$ for both cases (§3, pp. 6–7).

## Expansion

Formalize the two support counts separately and express the quotient witness by the polynomial identity $hQ=P$ with $Q\ne0$, retaining the displayed exponent tower.

## Related results

- [Term bounds and finite families for sparse polynomial compositions](https://github.com/facebookresearch/atlas-lean/blob/6582c277a088d4e0ae4707af5f2382cbb24837fc/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/finite-families-of-sparse-compositions/parametrizing-decompositions.md) states Zannier's existence of a computable bound for the term count of the expanded inner polynomial, rather than Karolus's explicit estimate for a quotient.

## Sources

- Christina Karolus, *Explicit bounds for composite lacunary polynomials*, *Glasnik Matematički*, Series III **54** (2019), no. 1, 11–20, DOI `10.3336/gm.54.1.02`. Locators for [arXiv:1704.04292v2](https://arxiv.org/abs/1704.04292v2): Theorem 1 p. 1; quotient versus expanded polynomial p. 2; Zannier's expansion recalled in §2, pp. 3–4; Lemma 1 and the general estimate in §3, pp. 4–7.
