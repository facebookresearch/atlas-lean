# Adelic congruence products have finite-index image in idele classes

Let $F$ be a number field, $0\ne b\in\mathcal O_F$, and $T$ a finite set of finite primes disjoint from $b$. At $P\in T$ choose an open subgroup $V_P\subseteq\mathcal O_{F_P}^\times$. At $P\mid b$ use $1+P^{\operatorname{ord}_P(b)}$, at other finite places use all integral units, at real places use the positive reals and at complex places use $\mathbb C^\times$. The resulting product $V\subseteq I_F$ has open finite-index image in $C_F$.

## Proof sketch

Every local factor is open and only finitely many finite factors differ from the integral units, so $V$ is open in the restricted-product topology. Its image in $C_F$ is open, giving a discrete quotient. An archimedean factor supplies every positive norm: use a positive real scalar, or its positive square root at a complex place with weight2. Thus every coset modulo the image of $V$ has a norm-one representative. The compact norm-one idele class group maps onto this discrete quotient, so it is finite.

## Depends on

- [Topological idele group](../../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/topological-idele-group.md)
- [Topological idele class group](../../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/topological-idele-class-group.md)

## Proof depends on

- [The norm-one idele class group is compact](norm-one-idele-class-group-compact.md)
- [The local integral units are open](../../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/is-open-local-integral-unit-subgroup.md)
- [Formula for the adelic norm](../../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/adelic-norm-apply.md)
- [Principal-unit congruence subgroups are open](principal-unit-congruence-subgroups-open.md)
- [Finitely many primes contain a nonzero ideal](../../../../dedekind-domains/prime-factorization-of-fractional-ideals/finite-set-of-is-prime-and-le.md)
- [Finite completion base change](../../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/the-finite-place-completion-tensor-product/completion-tensor-product-alg-equiv.md), for the finite-dimensional completion over $\mathbb Q_p$, using finite base change and the surjective projection to a completion factor

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Finite-index argument in the proof of(A.10), printed pp.83–84; specialized to the archimedean set of a number field.
