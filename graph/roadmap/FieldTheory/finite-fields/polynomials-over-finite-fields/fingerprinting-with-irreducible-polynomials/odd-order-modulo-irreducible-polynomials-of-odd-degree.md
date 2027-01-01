# Odd multiplicative order modulo irreducible polynomials of odd degree

Let $q=p^e$, where $p$ is an odd prime and $e\ge 1$, and let $n\ge 3$ be odd. Write $I_n$ for the number of monic irreducible polynomials $P\in\mathbb F_q[X]$ of degree $n$. Among these, let $\Omega_n$ count those for which the residue class of $X$ has odd multiplicative order in $(\mathbb F_q[X]/(P))^\times$.

The exact proportion is

$$\frac{\Omega_n}{I_n}=\frac{1}{2^{\nu_2(q-1)}}.$$

Here $\nu_2(q-1)$ is the exponent of $2$ in $q-1$. The class of $X$ is nonzero for every polynomial counted in $I_n$, since such a polynomial cannot divide $X$.

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md), for the coefficient field.
- [Monic irreducible polynomials](../../../../NumberTheory/function-fields/prime-factors-of-given-multiplicity-in-h-free-po/monic-irreducible.md), for the polynomial primes counted by degree.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md), for the class of $X$ modulo $(P)$.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), in the unit group of the residue field.
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the meaning of $\nu_2$ at $q-1$.

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), applied to the multiplicative groups of finite fields.
- [Finite subgroups of a cyclic group are determined by their orders](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md), for the subgroup of odd order whose index is a power of two.
- [Möbius inversion formula for divisor sums](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md), to count the elements of exact field degree.
- Ballot uses the root/minimal-polynomial correspondence in Lemma 4.1 (p. 49), the degree count for all monic irreducibles recalled on that page, and the odd-index valuation identity in Lemma 2.5 (p. 46).
- [Odd order of a root and of the variable modulo its minimal polynomial](odd-order-root-and-minimal-polynomial.md)
- [Counting elements of odd multiplicative order in a finite field](odd-order-element-count-in-finite-field.md)
- [Möbius inversion for odd-order elements of exact field degree](odd-order-elements-of-exact-field-degree.md)

## Expansion


The proof dependencies identify the odd-order condition on roots, count the odd-order subgroup in each extension field, and give the Möbius sum for elements of exact degree. Complete Ballot’s odd-degree argument by counting each qualifying degree-$n$ irreducible through its $n$ roots, using Lemma 2.5 (p. 46) to take the common odd-order proportion outside the divisor sum, and canceling the constant term using $\sum_{d\mid n}\mu(d)=0$ for $n>1$. Compare the remaining sum with the formula for $nI_n$ recalled on p. 49, as in equation (4.1) on p. 50.

## Related results

- [Monic irreducible polynomials of prime degree over Z/pZ](ncard-monic-irreducible-mul-of-prime.md), for the unfiltered count when both the degree and the field size are prime.
- [Gauss's formula for the number of monic irreducible polynomials over $\mathbb{F}_q$](https://github.com/facebookresearch/atlas-lean/blob/c18cb45396115c525de76feb810243cbc235d8e4/graph/roadmap/FieldTheory/finite-fields/structure-of-finite-fields/gauss-formula-for-irreducible-polynomials.md), for the unfiltered count in general.
- [Order of the root of a primitive polynomial](../primitive-polynomials-over-finite-fields/root-order-of.md), which instead imposes maximal multiplicative order.

## Sources

- Christian Ballot, [*Counting monic irreducible polynomials $P$ in $\mathbb F_q[X]$ for which order of $X$ (mod $P$) is odd*](https://doi.org/10.5802/jtnb.572), *Journal de Théorie des Nombres de Bordeaux* **19** (2007), no. 1, 41–58. Theorem 4.3, odd-degree equality on p. 49 and its proof on pp. 49–50; Lemma 2.5 and the definition of $m(n)$ on p. 46 identify the exponent with $\nu_2(q-1)$.
