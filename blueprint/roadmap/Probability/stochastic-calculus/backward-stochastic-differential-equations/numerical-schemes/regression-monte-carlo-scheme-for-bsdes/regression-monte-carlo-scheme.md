# Regression-based Monte Carlo scheme

*Setting.* Let $W$ be a $q$-dimensional [Brownian motion](../../../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) with its augmented filtration $(\mathcal F_t)_{0 \le t \le T}$ and consider
the decoupled equation $S_t = S_0 + \int_0^t b(s, S_s)\,ds + \int_0^t\sigma(s, S_s)\,dW_s$ in $\mathbb{R}^d$ and
$Y_t = \Phi(S) + \int_t^T f(s, S_s, Y_s, Z_s)\,ds - \int_t^T Z_s\,dW_s$ with $Y$ real and $Z \in \mathbb{R}^q$, each coordinate stochastic integral being the localized Itô integral against $W^j$, where $b$ and $\sigma$ are uniformly Lipschitz
in $(t, x)$, $f$ satisfies

$$
\begin{aligned}
&|f(t_2, x_2, y_2, z_2) - f(t_1, x_1, y_1, z_1)| \\
&\quad \le C_f\bigl(|t_2 - t_1|^{1/2} + |x_2 - x_1| \\
&\qquad + |y_2 - y_1| + |z_2 - z_1|\bigr),
\end{aligned}
$$

and $\Phi$ is Lipschitz for the uniform norm on continuous paths (assumptions (H1)–(H3)).

*Discretization.* For $N \ge 1$ let $h = T/N$, $t_k = kh$, $\Delta W_k = W_{t_{k+1}} - W_{t_k}$, and let $S^N$ be the Euler scheme
$S^N_0 = S_0$, $S^N_{t_{k+1}}$ $= S^N_{t_k} + b(t_k, S^N_{t_k})h + \sigma(t_k, S^N_{t_k})\Delta W_k$. Let $(P^N_{t_k})_{0 \le k \le N}$ be an $(\mathcal F_{t_k})$-adapted
Markov chain (for every $k < N$ and bounded Borel $g$, $E[g(P^N_{t_{k+1}}) \mid \mathcal F_{t_k}] = E[g(P^N_{t_{k+1}}) \mid P^N_{t_k}]$ almost surely) whose first components are $S^N_{t_k}$, and $\Phi_N$ a deterministic function with $E[\Phi_N(P^N_{t_N})^2] < \infty$ approximating
$\Phi(S)$. For each $k < N$ fix finite function bases $p_{0,k}$ and $p_{l,k}$, $1 \le l \le q$ (column vectors of functions of $P^N_{t_k}$ with
$E|p_{l,k}|^2 < \infty$), and functions $\rho^N_{l,k} \ge 1$ of $P^N_{t_k}$, $0 \le l \le q$; let $\xi : \mathbb{R} \to \mathbb{R}$ be a $C^2_b$ function with $\xi(x) = x$
for $|x| \le 3/2$, $|\xi| \le 2$ and $|\xi'| \le 1$, and define the truncations $\hat\rho^N_{l,k}(x)$ $= \rho^N_{l,k}(P^N_{t_k})\,\xi\bigl(x/\rho^N_{l,k}(P^N_{t_k})\bigr)$.

*Scheme.* Take $M$ independent simulations $(P^{N,m}_{t_k})_k$, $(\Delta W^m_k)_k$, $1 \le m \le M$, write $p^m_{l,k}$ for the bases evaluated
along the $m$-th path, $\hat\rho^{N,m}_{l,k}$ for the corresponding truncations, and

$$
f^m_k(\alpha_0, \dots, \alpha_q) = f(t_k, S^{N,m}_{t_k}, \alpha_0\cdot p^m_{0,k}, \dots, \alpha_q\cdot p^m_{q,k}).
$$

Fix the number $I$ of Picard iterations.
Start from $Y^{N,I,I,M,m}_{t_N} = \Phi_N(P^{N,m}_{t_N})$. Backward in $k = N - 1, \dots, 0$, given $Y^{N,I,I,M,m}_{t_{k+1}}$, set
$\alpha^{0,I,M}_k = 0$ and, for $i = 1, \dots, I$, let $\alpha^{i,I,M}_k = (\alpha^{i,I,M}_{l,k})_{0 \le l \le q}$ minimize

$$
\frac1M\sum_{m=1}^{M}\Bigl(Y^{N,I,I,M,m}_{t_{k+1}} - \alpha_0\cdot p^m_{0,k} + hf^m_k\bigl(\alpha^{i-1,I,M}_k\bigr) - \sum_{l=1}^{q}\alpha_l\cdot p^m_{l,k}\,\Delta W^m_{l,k}\Bigr)^2
$$

over $(\alpha_0, \dots, \alpha_q)$, taking the solution of minimal norm if it is not unique. Then
$Y^{N,i,I,M}_{t_k}$ $= \hat\rho^N_{0,k}(\alpha^{i,I,M}_{0,k}\cdot p_{0,k})$ and $\sqrt h\,Z^{N,i,I,M}_{l,t_k}$ $= \hat\rho^N_{l,k}(\sqrt h\,\alpha^{i,I,M}_{l,k}\cdot p_{l,k})$, and the
values used at the next step back are $Y^{N,I,I,M,m}_{t_k}$ $= \hat\rho^{N,m}_{0,k}(\alpha^{I,I,M}_{0,k}\cdot p^m_{0,k})$.

## Depends on

- [Multidimensional Brownian motion](../../../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Euler scheme for the forward diffusion](../step-process-scheme-for-bsdes/euler-scheme-for-the-forward-diffusion.md)
- [Localized Itô integral and integrals up to stopping times](../../../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Conditional expectation given a σ-field](../../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- E. Gobet, J.-P. Lemor and X. Warin, "A regression-based Monte Carlo method to solve backward stochastic differential equations", *The Annals of Applied Probability* 15(3):2172–2202, 2005, <https://doi.org/10.1214/105051605000000412>, Section 2.1 ((H1)–(H3), the Euler scheme (3), the Markov chain $P^N$ and $\Phi_N$), Section 2.2 (bases, simulations, truncations) and Section 2.3 (the scheme and the least-squares problem (4)). The source builds explicit functions $\rho^N_{l,k}$ from a priori estimates in its Proposition 2; this page leaves them as given functions bounded below by $1$. The source states that (H1)–(H3) give existence and uniqueness of $(S, Y, Z)$, citing earlier work; the scheme itself does not use that solution.
