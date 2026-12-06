# Richness of a finite solution set for a polynomial system

Let $P$ and $Q$ be finite lists of real polynomials in $n$ variables, used respectively as equations and weak inequalities. Fix a finite nonempty set $S$ of common zeros of $P$, whole numbers $d,k\ge0$ and reals $\delta,\varepsilon>0$. In the vector $v_d$ list each monomial of total degree at most $d$ exactly once, and set $M=|S|^{-1}\sum_{a\in S}v_d(a)v_d(a)^{\mathsf T}$. Use the uniform distribution on this fixed set.

The set $S$ is **$(\delta,k,\varepsilon)$-rich up to degree $d$** for $(P,Q)$ when all three clauses hold:

1. Every nonzero eigenvalue of $M$ is at least $\delta$.
2. For every $c\in\ker M$ there exist real polynomials $\lambda_i$ such that $c^{\mathsf T}v_d=\sum_i\lambda_i p_i$, each nonzero product of total degree at most $k$.
3. For every $a\in S$ and every $q\in Q$, $q(a)>\varepsilon$. This clause is vacuous if $Q$ is empty.

## Depends on

- Monomials of bounded total degree, polynomial identities, the kernel of a real matrix and the eigenvalues of a real symmetric matrix. The moment matrix here is the uniform average over actual points, not an arbitrary pseudoexpectation.

## Proof depends on

None.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, Definition 3 (degree of a derivation), p. 80:4, and §2.2, Definition 5, p. 80:5. Definition 5 puts the parameters in the order used above; the statement of Theorem 10 lists $k$ first. The remark following the definition also considers nonuniform distributions; they are not part of this finite-set definition.
