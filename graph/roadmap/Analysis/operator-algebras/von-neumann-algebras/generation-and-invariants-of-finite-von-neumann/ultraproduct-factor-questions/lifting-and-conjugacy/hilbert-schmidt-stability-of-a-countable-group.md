# Hilbert–Schmidt stability of a countable group

**Definition (Spaas, Definition 1).** Let $\Gamma$ be a countable discrete group. For a positive integer $k$, write $U(k)$ for the group of complex $k\times k$ unitary matrices and use the normalized Hilbert–Schmidt norm $\|X\|_2=(k^{-1}\operatorname{Tr}(X^*X))^{1/2}$, where $\operatorname{Tr}$ is the ordinary matrix trace.

The group $\Gamma$ is Hilbert–Schmidt stable if, for every sequence of positive integers $(k_n)$ and every sequence of maps $\phi_n:\Gamma\to U(k_n)$ satisfying

$$
\lim_{n\to\infty}\|\phi_n(gh)-\phi_n(g)\phi_n(h)\|_2=0\qquad\text{for every }g,h\in\Gamma,
$$

there are group homomorphisms $\psi_n:\Gamma\to U(k_n)$ such that

$$
\lim_{n\to\infty}\|\phi_n(g)-\psi_n(g)\|_2=0\qquad\text{for every }g\in\Gamma.
$$

In particular, $\psi_n$ takes values in the same unitary group as $\phi_n$.

## Depends on

None.

## Sources

- Pieter Spaas, [Hilbert–Schmidt stability for graph products](https://arxiv.org/abs/2603.02058v1), Definition 1 (p. 1) and the trace and norm conventions immediately following it (pp. 1–2).
