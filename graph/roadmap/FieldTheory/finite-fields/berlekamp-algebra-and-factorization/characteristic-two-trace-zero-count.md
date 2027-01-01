# Half the elements of a finite field of characteristic two have trace zero

Let $F$ be a finite [field](../../../Algebra/rings-and-fields/field.md) of order $q = 2^w$ with $w \ge 1$, and define $M_1(T) = \sum_{j=0}^{w-1} T^{2^j} \in F[T]$. For every $a \in F$, $M_1(a)$ is the image in $F$ of the absolute [trace](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md) $\operatorname{Tr}_{F/\mathbb{F}_2}(a) \in \mathbb{F}_2 = \{0, 1\}$, and $a \mapsto M_1(a)$ is a surjective $\mathbb{F}_2$-linear map $F \to \{0, 1\} \subseteq F$. Consequently,

$$
|\{a \in F : M_1(a) = 0\}| = |\{a \in F : M_1(a) = 1\}| = \frac{q}{2} = 2^{w-1}.
$$

In particular, for $a$ drawn uniformly from $F$, $M_1(a)$ is uniformly distributed on $\{0, 1\}$, so $\mathbb{P}(M_1(a) = 0) = 1/2$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Trace of an element of a commutative algebra](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md), for the absolute trace $\operatorname{Tr}_{F/\mathbb{F}_2}$
- [The Galois field with pⁿ elements](../finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Summing the Frobenius iterates of a field element](../structure-of-finite-fields/trace-as-a-sum-of-frobenius-powers/summing-the-frobenius-iterates-of-a-field-elemen.md)
- [Nondegeneracy of the absolute trace on a finite field](finite-field-trace-nondegenerate.md)

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.4.2, equation (20.4), pp. 532–533, and §20.5, Stage 2, p. 540.
