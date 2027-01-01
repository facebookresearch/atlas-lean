# Reindexing a scalar trace split

**Lemma (Castillejos–Evington–Tikuisis–White, proof of Proposition 2.3, condition (ii′)).** Let $A$ be a separable $C^*$-algebra with nonempty weak-* compact tracial state space $T(A)$. Fix a free ultrafilter $\omega$ on $\mathbb N$, let $A^\omega$ denote the uniform tracial ultrapower, and let $T_\omega(A)$ be the traces on it induced by sequences in $T(A)$. Write $\iota(a)$ for the class of the constant sequence at $a\in A$. Suppose $0<\lambda<1$ and a projection $p\in A^\omega$ commutes with $\iota(A)$ and satisfies

$$
\rho(\iota(a)p)=\lambda\rho(\iota(a))
\qquad(a\in A,\ \rho\in T_\omega(A)).
$$

Let $S\subseteq A^\omega$ be a $C^*$-subalgebra separable for the norm $\|x\|_{2,T_\omega(A)}=\sup_{\rho\in T_\omega(A)}\rho(x^*x)^{1/2}$. Then there is a projection $q\in A^\omega$ commuting with every element of $S$ such that

$$
\rho(sq)=\lambda\rho(s)
\qquad(s\in S,\ \rho\in T_\omega(A)).
$$

In the proof, choose bounded representative sequences $(s_n^{(m)})_{n\ge 1}$ for a dense sequence $(s^{(m)})_{m\ge 1}$ in $S$, and choose a sequence $(p_k)$ of positive contractions representing $p$. Write $\|x\|_{2,T(A)}=\sup_{\tau\in T(A)}\tau(x^*x)^{1/2}$ for $x\in A$ and $[x,y]=xy-yx$. At coordinate $n$, select $r(n)$ so that $\|p_{r(n)}-p_{r(n)}^2\|_{2,T(A)}\le 1/n$ and, for every $1\le m\le n$, both $\|[p_{r(n)},s_n^{(m)}]\|_{2,T(A)}\le 1/n$ and $\sup_{\tau\in T(A)}|\tau(s_n^{(m)}p_{r(n)})-\lambda\tau(s_n^{(m)})|\le 1/n$. The sequence $(p_{r(n)})_{n\ge 1}$ represents the projection $q$. For each fixed $m$ the bounds give commutation and trace splitting on $s^{(m)}$ in the quotient, and density in the uniform tracial norm extends both identities to all of $S$.

## Depends on

- [Uniform tracial quotient and all-order trace splitting](uniform-tracial-quotient-and-trace-splitting.md).

## Sources

- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>. [arXiv:1912.04207v3](https://arxiv.org/pdf/1912.04207v3), §2, proof of Proposition 2.3, condition (ii′) and equations (2.6)–(2.9), pp. 10–11.
