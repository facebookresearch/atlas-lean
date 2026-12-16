# A coset bound for the roots of a finite-field trinomial

Let $q$ be a prime power, let $n>s>0$ be integers, and let $a,b\in\mathbb F_q^\times$. Consider the trinomial

$$f(X)=X^n+aX^s+b\in\mathbb F_q[X].$$

Set $\delta=\gcd(n,s,q-1)$ and let $H$ be the subgroup of order $\delta$ in $\mathbb F_q^\times$. The set of roots of $f$ in $\mathbb F_q$ is a union of at most

$$\left\lfloor\frac12+\sqrt{\frac{q-1}{\delta}}\right\rfloor$$

multiplicative cosets of $H$. In particular, if $R(f)$ denotes the number of **distinct** roots in the field, then

$$R(f)\leq \delta\left\lfloor\frac12+\sqrt{\frac{q-1}{\delta}}\right\rfloor.$$

Here a coset is $uH=\{uh:h\in H\}$ for $u\in\mathbb F_q^\times$. The constant term is nonzero, so zero contributes no root; the root set can be empty.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../GroupTheory/group-basics/lagrange-theorem.md), for cosets and their sizes in a finite group.
- [Finite subgroups of a cyclic group are determined by their orders](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md), for uniqueness of the subgroup of the specified order in a cyclic group.

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for the power map $x\mapsto x^\delta$: its kernel has order $\delta$, its image has order $(q-1)/\delta$, and a nonempty fiber is a coset of the kernel.
- Kelley–Owen, Lemmas 2.2–2.3 (v4, p. 5): after normalizing the constant term, dilating the variable by each of the $r$ roots in a subgroup of order $N$ gives $r$ trinomials. For exponents relatively prime to $N$ jointly, the resulting trinomials are distinct and any two have only $1$ as a common root inside that subgroup. Thus $r(r-1)+1\leq N$ when $r>0$.
- Apply that count in the image of the power map: the reduced exponents $n/\delta,s/\delta$ and the image order have gcd one. Each root there lifts to a full coset in $\mathbb F_q^\times$ (v4, proof of Theorem 1.2, pp. 5–6).

## Expansion

Formalize the bound on the number of root cosets and deduce the distinct-root count in Kelley–Owen, Theorem 1.2 (v4, p. 2).

## Related results

- [A polynomial over an integral domain has at most as many roots as its degree](../roots-and-multiplicities-of-univariate-polynomia/card-roots-le-degree.md)

## Sources

- Zander Kelley and Sean W. Owen, [*Estimating the number of roots of trinomials over finite fields*](https://doi.org/10.1016/j.jsc.2016.08.008), *Journal of Symbolic Computation* 79, Part 1 (2017), 108–118. Locators in the authors’ [arXiv:1510.01758v4](https://arxiv.org/abs/1510.01758v4): Theorem 1.2 and the ensuing distinct-root bound, p. 2; Definition 2.1 and Lemmas 2.2–2.3, p. 5; proof of Theorem 1.2, pp. 5–6.
