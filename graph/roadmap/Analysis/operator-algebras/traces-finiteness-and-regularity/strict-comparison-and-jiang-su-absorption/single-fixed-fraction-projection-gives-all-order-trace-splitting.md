# A single fixed-fraction projection gives all-order trace splitting

**Lemma (Castillejos–Evington–Tikuisis–White, Proposition 2.3(ii) ⇒ (i)).** Let $A$ be a separable $C^*$-algebra with nonempty weak-* compact tracial state space $T(A)$. Fix a free ultrafilter $\omega$ on $\mathbb N$. Let $A^\omega$ be the quotient of the operator-norm bounded sequences in $A$ by the sequences $(a_n)$ satisfying $\lim_{n\to\omega}\sup_{\tau\in T(A)}\tau(a_n^*a_n)^{1/2}=0$. Let $\iota(a)$ denote the class of the constant sequence with value $a$, and let $T_\omega(A)$ consist of the traces $[(a_n)]\mapsto\lim_{n\to\omega}\tau_n(a_n)$ for sequences $(\tau_n)$ in $T(A)$.

Suppose some real number $\lambda\in(0,1)$ and some projection $p\in A^\omega$ satisfy: $p$ commutes with $\iota(a)$ and $\rho(\iota(a)p)=\lambda\rho(\iota(a))$ for every $a\in A$ and $\rho\in T_\omega(A)$. Then for every integer $k\geq 1$ there are pairwise orthogonal projections $p_1,\ldots,p_k\in A^\omega$ that commute with every $\iota(a)$, sum to $1_{A^\omega}$, and satisfy

$$
\rho(\iota(a)p_j)=\frac{1}{k}\rho(\iota(a))\qquad(a\in A,\ \rho\in T_\omega(A),\ 1\leq j\leq k).
$$

## Depends on

- [Approximate identities give the unit of the uniform tracial ultrapower](approximate-identity-unit-of-uniform-tracial-ultrapower.md).

## Sources

- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>; [arXiv:1912.04207v3](https://arxiv.org/pdf/1912.04207v3), §2, p. 9, Definition 2.1 and its footnote 6; pp. 10–11, Proposition 2.3(ii) ⇒ (i).
