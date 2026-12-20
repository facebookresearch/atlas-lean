# Uniform homology vanishing for polynomial congruence subgroups

For a prime $p$ and positive integers $a,k$, let $\Gamma_a(k)$ be the group of $a\times a$ determinant-one matrices over $\mathbb F_p[t]$ congruent to the identity modulo $t^k$. Write $H_j(G;\mathbb F_2)$ for group homology with the trivial action on the coefficient field.

For every natural number $N$ there is a natural number $Q$ such that for every odd prime $p>Q$, all integers $j>0$ and $2j+2\le a\le N$, and every integer $k\ge1$,

$$
H_j(\Gamma_a(k);\mathbb F_2)=0.
$$

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Kernel of a homomorphism from a group](../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

None.

## Expansion

Give the separate homology bound for matrices specializing to upper unitriangular matrices and the induction transferring that bound to the congruence subgroups, as in `gamma_vanishing_of_u`.

## Sources

- [Congruence subgroups](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/GroupTheory/Congruence/Basic.lean#L16-L20) and [`uniform_u_homology`, `gamma_vanishing_of_u` and `uniform_gamma_vanishing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L19-L69).
- [Comparator record for `CoboundaryExpanders`](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2487-L2524), 10 October 2026, for the [enclosing theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/Coboundary/Main.lean#L88-L112).
