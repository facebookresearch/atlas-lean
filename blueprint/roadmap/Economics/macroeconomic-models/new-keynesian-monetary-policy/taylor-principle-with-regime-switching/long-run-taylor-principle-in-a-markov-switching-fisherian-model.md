# Long-run Taylor principle in a Markov-switching Fisherian model

Let $\alpha_1, \alpha_2 > 0$ and let $P = (p_{ij})$ be a $2\times2$ stochastic matrix. Put

$$M = \begin{pmatrix}\alpha_1^{-1} & 0\\ 0 & \alpha_2^{-1}\end{pmatrix}\begin{pmatrix}p_{11} & p_{12}\\ p_{21} & p_{22}\end{pmatrix},$$

the source's (46). On a filtered probability space, call a sequence of $\mathbb{R}^2$-valued random vectors $x_t = (x_{1t}, x_{2t})'$, $t \ge 0$, a *solution* if it is adapted, $\sup_t\|x_t\|_\infty < \infty$, and
$x_t = M\,E_tx_{t+1}$ for all $t$ (the source's (47)).

1. *Determinacy* (Proposition 1). The only solution is $x \equiv 0$ if and only if the spectral radius $\rho(M)$ is less than $1$.
2. *Long-run Taylor principle* (Lemma 1, Proposition 2). Suppose $\alpha_i > p_{ii}$ for $i = 1, 2$. Then $\rho(M) < 1$ if and only if the source's condition (57) holds:

    $$(1 - \alpha_2)p_{11} + (1 - \alpha_1)p_{22} + \alpha_1\alpha_2 > 1 .$$

    In that case $\alpha_i > 1$ for some $i$.

*Proof.*

*Part 1.*

- *Sufficiency.* $M$ has nonnegative entries. Let $K \in [0, \infty)^2$ bound $|x_{it}|$ for all $t$. Then $|x_t| = |ME_tx_{t+1}| \le ME_t|x_{t+1}| \le MK$ componentwise, so $MK$ is again a bound. Inductively $M^nK$ is a bound for every
  $n$. If $\rho(M) < 1$, then $M^nK \to 0$, so $x \equiv 0$.

- *Necessity.* By the Perron–Frobenius theorem, the nonnegative matrix $M$ has the eigenvalue $\lambda_1 = \rho(M)$ with an eigenvector $v \ne 0$ with nonnegative entries. If $\lambda_1 \ge 1$, then the deterministic
  sequence $x_t = \lambda_1^{-t}v$ is bounded, nonzero and satisfies $Mx_{t+1} = \lambda_1^{-t}v = x_t$.

*Part 2.*

- *Location of the eigenvalues.* The eigenvalues of the nonnegative matrix $M$ are real, because the discriminant of its characteristic polynomial $q(\lambda) = \lambda^2 - (\operatorname{tr}M)\lambda + \det M$ is
  $(m_{11} - m_{22})^2 + 4m_{12}m_{21} \ge 0$. Since $|\lambda_2| \le \lambda_1$, $\rho(M) < 1$ exactly when the larger root $\lambda_1$ is below $1$.

- *Reduction to $q(1) > 0$.* The diagonal entries $p_{ii}/\alpha_i$ are below $1$, so the vertex $\operatorname{tr}M/2$ of $q$ is below $1$. Hence $\lambda_1 < 1$ if and only if $q(1) = \det(I - M) > 0$.
- *Rewriting $q(1)$.* Using $p_{12} = 1 - p_{11}$ and $p_{21} = 1 - p_{22}$,

    $$\alpha_1\alpha_2\det(I - M) = (\alpha_1 - p_{11})(\alpha_2 - p_{22}) - (1 - p_{11})(1 - p_{22}) = \alpha_1\alpha_2 + p_{11}(1 - \alpha_2) + p_{22}(1 - \alpha_1) - 1 .$$

    So $\rho(M) < 1$ if and only if (57) holds.

- *Some $\alpha_i > 1$.* If $\alpha_1, \alpha_2 \le 1$, then $0 < \alpha_i - p_{ii} \le 1 - p_{ii}$, so

    $$(\alpha_1 - p_{11})(\alpha_2 - p_{22}) \le (1 - p_{11})(1 - p_{22}),$$

    and (57) fails. $\square$

A numerical check over $100{,}000$ random draws with $\alpha_i > p_{ii}$ finds no disagreement between $\rho(M) < 1$ and (57).

In the source, $\alpha_i$ is the response of the nominal interest rate to inflation in policy regime $i$ in the Fisherian model $\alpha_{s_t}\pi_t = E_t\pi_{t+1} + r_t$, the regime $s_t$ follows a Markov chain with transition
matrix $P$, and $x_{it}$ is the difference, in regime $i$, between any bounded solution for inflation and the minimum-state-variable solution; the source defines determinacy as the existence of a unique bounded solution of (47). Its extension to the
New Keynesian model (Section II), the policy experiments and the quantitative results are not stated here. The proofs are this page's own; the argument for part 2 uses the characteristic polynomial
at $1$ in place of the source's explicit eigenvalue formulas (48)–(49).

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Sources

- T. Davig and E. M. Leeper, "Generalizing the Taylor principle", *American Economic Review* 97(3):607–635, 2007, <https://doi.org/10.1257/aer.97.3.607>, Section I.B, equation (57); and Appendix A, equations (43)–(70), Proposition 1, Definition 1, Lemma 1 and Proposition 2 (pp.611–612 and 626–630).
