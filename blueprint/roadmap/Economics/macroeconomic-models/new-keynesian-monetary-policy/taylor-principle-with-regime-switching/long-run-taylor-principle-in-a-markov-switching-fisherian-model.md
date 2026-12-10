# Long-run Taylor principle in a Markov-switching Fisherian model

Let $\alpha_1, \alpha_2 > 0$ and let $P = (p_{ij})$ be a $2\times2$ stochastic matrix. Put

$$M = \begin{pmatrix}\alpha_1^{-1} & 0\\ 0 & \alpha_2^{-1}\end{pmatrix}\begin{pmatrix}p_{11} & p_{12}\\ p_{21} & p_{22}\end{pmatrix},$$

the source's (46). On a filtered probability space, call a sequence of $\mathbb{R}^2$-valued random vectors $x_t = (x_{1t}, x_{2t})'$, $t \ge 0$, a *solution* if it is adapted, $\sup_t\|x_t\|_\infty < \infty$, and
$x_t = M\,E_tx_{t+1}$ for all $t$ (the source's (47)).

1. *Determinacy* (Proposition 1). The only solution is $x \equiv 0$ if and only if the spectral radius $\rho(M)$ is less than $1$.
2. *Long-run Taylor principle* (Lemma 1, Proposition 2). Suppose $\alpha_i > p_{ii}$ for $i = 1, 2$. Then $\rho(M) < 1$ if and only if the source's condition (57) holds:

    $$(1 - \alpha_2)p_{11} + (1 - \alpha_1)p_{22} + \alpha_1\alpha_2 > 1 .$$

    In that case $\alpha_i > 1$ for some $i$.

In the source, $\alpha_i$ is the response of the nominal interest rate to inflation in policy regime $i$ in the Fisherian model $\alpha_{s_t}\pi_t = E_t\pi_{t+1} + r_t$, the regime $s_t$ follows a Markov chain with transition
matrix $P$, and $x_{it}$ is the difference, in regime $i$, between any bounded solution for inflation and the minimum-state-variable solution; the source defines determinacy as the existence of a unique bounded solution of (47). Its extension to the
New Keynesian model (Section II), the policy experiments and the quantitative results are not stated here.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Sources

- T. Davig and E. M. Leeper, "Generalizing the Taylor principle", *American Economic Review* 97(3):607–635, 2007, <https://doi.org/10.1257/aer.97.3.607>, Section I.B, equation (14); and Appendix A, equations (43)–(70), Proposition 1, Definition 1, Lemma 1 and Proposition 2 (pp.611–612 and 626–630).
