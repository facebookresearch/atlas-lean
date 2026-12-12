# Expansion for the standard quadratic phase

Let $N\subset\mathbb R^m$ be a compact neighbourhood of $0$, with $m\ge1$, and let $A$ be complex-valued and real analytic on an open neighbourhood of $N$, with Taylor coefficients $a_\alpha$ in the monomials $x^\alpha$ at $0$. Let $S(x)=\sum_{j=1}^m x_j^2$. For every integer $L\ge0$, as $\lambda\to+\infty$ the integral $\int_N A(x)e^{-\lambda S(x)}\,dx$ equals $\sum_{|\alpha|\le L} a_\alpha\beta_\alpha\lambda^{-(m+|\alpha|)/2}+O(\lambda^{-(m+L+1)/2})$. Here $|\alpha|=\sum_j\alpha_j$, $\beta_\alpha=0$ if some $\alpha_j$ is odd, and $\beta_{2b}=\pi^{m/2}\prod_{j=1}^m (2b_j)!/(4^{b_j}b_j!)$ for $b\in\mathbb N^m$.

## Expansion

Proof prerequisites:

- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §5.1, Theorem 5.1, printed p. 131; §5.2, Proposition 5.6, Corollary 5.7 and proof of Theorem 5.1, printed pp. 135–137. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=131).
