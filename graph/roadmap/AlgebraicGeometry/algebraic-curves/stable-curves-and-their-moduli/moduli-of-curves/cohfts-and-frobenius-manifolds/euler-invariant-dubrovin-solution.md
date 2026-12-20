# The Euler-invariant solution of Dubrovin's system

Let $\Omega$ be a homogeneous complex CohFT with flat unit and semisimple Frobenius algebra at the origin. Use the family $\Omega^t$ with insertions of $-t$ and let $\xi$ be its Euler field. Work locally at the origin of its genus-zero Frobenius manifold, allowing formal parameters. Write $C_v$ for multiplication by a tangent vector $v$ at $t$.

Choose canonical coordinates $u_i$ in which $P_i=\partial/\partial u_i$ are the primitive idempotents and $\xi=\sum_i u_iP_i$. Let $U=\operatorname{diag}(u_1,\ldots,u_N)$, where $N$ is the dimension. Let $\Pi$ take the standard basis of $\mathbb C^N$ to $P_i/\sqrt{\eta(P_i,P_i)}$ in a flat trivialization, with the ordering and square roots fixed locally.

Let $B_t(z)$ denote the endomorphism series in the smooth-curve formula for $\Omega^t$. In the normalized frame put $R_t(z)=\Pi^{-1}B_t(z)\Pi$. Then $R_t$ is the unique series $I+\sum_{k\ge 1}R_k(t)z^k$ with

$$
R_t(z)R_t(-z)^{\mathsf T}=I,\qquad \xi(R_k)=-kR_k
$$

for which the formal fundamental solution

$$
F(t,z)=\Pi R_t(z)\exp(-U/z)
$$

satisfies Dubrovin's equations

$$
\partial_v F=-z^{-1}C_v F
$$

in all base directions $v$. Here $\xi$ differentiates the matrix entries, $\partial_v$ uses the flat trivialization, and the exponential is a formal factor; no analytic convergence in $z$ is assumed.

## Depends on

- [Euler homogeneity and the shifted family](euler-homogeneity-of-a-cohft.md)
- [The series in the smooth-curve formula](smooth-curve-formula-and-flat-unit.md)
- [Semisimple Frobenius manifolds and canonical coordinates](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Dubrovin's deformed flat connection](dubrovin-deformed-flat-connection.md)

## Proof depends on

- [The smooth-curve formula and the flat unit](smooth-curve-formula-and-flat-unit.md)
- [Variation of cotangent classes on forgetting a mark](../tautological-ring/psi-class-pullback-comparison-lemma.md)
- [Variation of $\kappa$-classes on forgetting a mark](../tautological-ring/kappa-class-pullback-formula.md)
- [Looijenga's stable cohomology formula](stable-cohomology-of-pointed-curves.md)
- [The normalized idempotent basis](topological-field-theory-and-semisimple-classification.md)

## Sources

- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), [arXiv:0712.0160v3](https://arxiv.org/abs/0712.0160v3), Definition 7.1, §7.4, Proposition 7.7(a), Proposition 7.19, §8.1, Propositions 8.2(ii) and 8.4 and Corollary 8.5, pp. 33–35 and 38–40. The smooth-curve series $B_t$ is Teleman's $E_t$.
