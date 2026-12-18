# First splitting at the third quadratic iterate

**Lemma (Goksel, §1 and equation (4.6)).** Let $f\in\mathbb F_q[X]$ be monic quadratic over a finite field of odd characteristic, with critical point $b_0$. Set $b_{i+1}=f(b_i)$ for $i\ge 0$. Assume that $b_0,b_1,b_2,b_3$ are pairwise distinct and that $f(b_3)=b_3$. Let $g\in\mathbb F_q[X]$ be monic irreducible of even degree. Suppose that $g(b_1)$ and $g(b_2)$ are nonsquares and that $g(b_3)$ is a square in $\mathbb F_q$.

Then $g(f(X))$ and $g(f(f(X)))$ are irreducible over $\mathbb F_q$. There is a monic irreducible polynomial $H\in\mathbb F_q[X]$ such that

$$ g(f(f(f(X))))=H(X)H(2b_0-X), $$

where the two factors on the right are monic and irreducible.

## Depends on

- [Polynomials in one variable over a semiring](../polynomial-ring.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)
- [Non-squares in a finite field](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/exists-eq-mul-mul-self-of-not-is-square.md)
- [Preperiodic point of a given type](../../../../Dynamics/topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md)

## Sources

- Vefa Goksel, [*A note on the factorization of iterated quadratics over finite fields*](https://doi.org/10.5802/jtnb.1358), *Journal de Théorie des Nombres de Bordeaux* **38** (2026), no. 1, 163–178, §1, the irreducibility criterion following Example 1.2, p. 166; §4, proof of Theorem 1.7, equation (4.6), p. 174.
