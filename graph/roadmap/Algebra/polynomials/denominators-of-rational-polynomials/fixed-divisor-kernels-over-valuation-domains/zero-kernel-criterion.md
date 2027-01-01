# A zero-kernel criterion for absolute irreducibility in an integer-valued polynomial ring

Let $R$ be a discrete valuation domain with maximal ideal $\pi R$, finite residue field $R/\pi R$, and fraction field $K$. Write $v$ for its additive valuation, with $v(\pi)=1$ and $v(0)=+\infty$. The ring in which factorizations are considered is

$$
\operatorname{Int}(R)=\{H\in K[x]: H(a)\in R\text{ for every }a\in R\}.
$$

Take a nonconstant $f\in R[x]$ whose coefficients generate the unit ideal. Up to a unit of $R$, write $f=\prod_{g\in P}g^{m_g}$, taking one $g$ from each associate class of irreducible factors in $R[x]$ and its multiplicity $m_g\ge1$. Assume that the numerator is not a proper power, with units disregarded as in this factorization: $\gcd\{m_g:g\in P\}=1$.

Let $n=\min_{a\in R}v(f(a))>0$, the valuation of the fixed divisor (the gcd of the values of $f$). Set $W(f)=\{a\in R:v(f(a))=n\}$. Each $a\in W(f)$ gives a row of finite integers $(v(g(a)))_{g\in P}$. Define the **fixed-divisor kernel** as the common nullspace of all these rows over the rationals:

$$
\operatorname{fd\text{-}ker}(f)=\left\{z\in\mathbb Q^{P}:\sum_{g\in P} z_g v(g(a))=0\quad\text{for every }a\in W(f)\right\}.
$$

Then $F=f/\pi^n$ is **absolutely irreducible in $\operatorname{Int}(R)$ if and only if $\operatorname{fd\text{-}ker}(f)=\{0\}$**. Here absolute irreducibility means that $F$ is irreducible and, for each integer $j\ge1$, every factorization of $F^j$ into irreducibles agrees with the product of $j$ copies of $F$ up to permutation and multiplication of factors by units. This is a property of powers in the same ring, not irreducibility after extending scalars.

## Depends on

- [Discrete valuation rings](../../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md) gives the setting: $R$ is a discrete valuation domain with maximal ideal $\pi R$.
- [Rank-one discrete valuations and normalization](../../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuations.md) gives the valuation $v$ of $R$; this page uses its normalized additive form, with values in $\mathbb Z\cup\{+\infty\}$, $v(\pi)=1$ and $v(0)=+\infty$. It defines $n$, the witness set $W(f)$ and the rows $(v(g(a)))_{g\in P}$.
- [Uniformizers for a discrete valuation](../../../../RingTheory/valuation-rings/discrete-valuation-rings/uniformizer.md) gives $\pi$, an element of valuation one, so that $\pi R$ is the maximal ideal.
- The [Residue field of a local ring](../../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) is $R/\pi R$ here; the rows use the valuation on $K$, not reduction of the values modulo $\pi$.
- A [Primitive polynomial](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-polynomial.md) over the DVR has no common nonunit divisor of its coefficients; [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md) gives the factor multiplicities defining $P$ and $m$.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md) supplies the factorization condition for a nonzero nonunit in $\operatorname{Int}(R)$; associates differ by a unit, here a constant in $R^\times$.
- [Fraction classes of an integral domain form a field](../../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) gives the fraction field $K$ of $R$, which contains the coefficients of the elements of $\operatorname{Int}(R)\subseteq K[x]$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the rings $K[x]$ and $R[x]$; $f$ and the factors $g\in P$ lie in $R[x]$.
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) gives the units of $R$, used for "up to a unit of $R$" and for associates.

## Proof depends on

- Fact 3.10 (as recalled from Chapman and McClain, v3, p. 6) writes a nonconstant divisor of $F^j$ in $\operatorname{Int}(R)$, up to a unit, as $\prod_{g\in P}g^{k_g}/\pi^\ell$ with nonnegative integer exponents.
- Lemma 4.7 (v3, p. 8) puts $k-(\ell/n)m$ in the fixed-divisor kernel, so if that kernel is zero then the coprimality of the multiplicities forces $\ell/n$ to be an integer and the divisor is associated to a power of $F$.
- Theorem 1 (v3, pp. 3 and 10–11) gives the opposite implication: a nonzero fixed-divisor kernel rules out absolute irreducibility of $F$.

## Expansion

Formalize the witness rows and their rational kernel, then prove both directions of the criterion for factorizations in $\operatorname{Int}(R)$.

## Related results

- [Unique factorization of powers of a normalized ordering product](https://github.com/facebookresearch/atlas-lean/blob/60cb0f0559cc6704e2ed8cedef5ba3bcf2fdc981/graph/roadmap/RingTheory/dedekind-domains/bhargava-p-orderings/absolute-irreducibility-of-ordering-products/powers-of-a-normalized-ordering-product.md) treats products formed from an ordering; the kernel criterion does not require linear numerator factors.
- [Strong atoms of integer-valued polynomials with square-free denominator](https://github.com/facebookresearch/atlas-lean/blob/e5c549b1e4bde799f3d35c1590c5f65665917bb3/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/strong-atoms-with-square-free-denominator.md) gives a graph criterion over the integers under a square-free denominator hypothesis.

## Sources

- Moritz Hiebler, Sarah Nakato and Roswitha Rissner, [*Characterizing absolutely irreducible integer-valued polynomials over discrete valuation domains*](https://doi.org/10.1016/j.jalgebra.2023.06.026), *Journal of Algebra* **633** (2023), 696–721. Locators for [arXiv:2211.15981v3](https://arxiv.org/abs/2211.15981v3): Theorem 2, p. 4, proof p. 11; Definitions 3.1–3.5, p. 5; Convention 3.7, Remark 3.9 and Fact 3.10, p. 6; Definition 4.1, p. 7; Lemma 4.7, p. 8; Theorem 1, p. 3, proof pp. 10–11.
