# Fano factor of unimolecular birth–death and bursty gene expression

For constitutive production and first-order decay $\emptyset \to X \to \emptyset$, the stationary LNA Lyapunov equation reproduces the exact Poisson Fano factor $\operatorname{Var}(N)/\mathbb{E}[N] = 1$, whereas in the two-stage model of gene expression with fast mRNA decay the stationary protein number is negative binomial with Fano factor $1 + b$, $b$ the mean number of proteins made per mRNA.

1. **Constitutive birth–death.** Fix constitutive production rate $k_0 > 0$ and first-order degradation rate $\gamma > 0$ in unit volume ($\Omega = 1$), with reactions $\emptyset \xrightarrow{k_0} X$ (jump $+1$, rate $k_0$) and $X \xrightarrow{\gamma} \emptyset$ (jump $-1$, rate $\gamma x$). The deterministic equilibrium is $x^* = k_0 / \gamma > 0$, with $J = -\gamma < 0$ and $B = k_0 + \gamma x^* = 2 k_0$. The one-dimensional stationary Lyapunov equation $2 J \Sigma^* + B = 0$ gives $\Sigma^* = k_0 / \gamma = x^*$, hence **Fano factor** $\Sigma^* / x^* = 1$.

2. **Two-stage gene expression (Shahrezaei–Swain, Eqs. (8)–(9)).** mRNAs are transcribed at rate $v_0$ and degraded at rate $d_0$ per mRNA; each mRNA is translated into proteins at rate $v_1$, and proteins are degraded at rate $d_1$ per protein. With $a = v_0 / d_1$, $b = v_1 / d_0$ and $\gamma = d_0 / d_1$, in the limit $\gamma \to \infty$ with $a$ and $b$ fixed the stationary distribution of the protein number is negative binomial, with mean $ab$ and variance $ab(1 + b)$. Hence the **Fano factor** is $1 + b$.

*Remark.* For the birth–death model all propensities are affine, so by the first-moment equation the mean of the CME solution solves the deterministic rate equation $\dot{x} = k_0 - \gamma x$. In the two-stage model of Thattai and van Oudenaarden (2001), the stationary Fano factor is $1 + b / (1 + \eta)$ where $\eta = \gamma_p / \gamma_m$ is the protein-to-mRNA decay-rate ratio, recovering $1 + b$ in the fast-mRNA limit $\eta \to 0^+$.

## Depends on

- [Stationary Lyapunov equation of the linear noise approximation](stationary-lyapunov-equation-of-the-linear-noise-approximation.md)
- [First-moment equation of the CME and bimolecular closure discrepancy](cme-first-moment-equation-and-closure-discrepancy.md)

## Proof depends on

- [Stationary Lyapunov equation of the linear noise approximation](stationary-lyapunov-equation-of-the-linear-noise-approximation.md)
- [First-moment equation of the CME and bimolecular closure discrepancy](cme-first-moment-equation-and-closure-discrepancy.md)

## Sources

- V. Shahrezaei and P. S. Swain, "Analytical distributions for stochastic gene expression", *Proceedings of the National Academy of Sciences* 105(45) (2008), 17256–17261, Sec. "A Two-Stage Model of Gene Expression", Eqs. (8)–(9) (negative-binomial steady state, with mean $ab$ and variance $\langle n \rangle (1 + b)$). <https://doi.org/10.1073/pnas.0803850105>
- N. Friedman, L. Cai, and X. S. Xie, "Linking Stochastic Dynamics to Population Distribution: An Analytical Framework of Gene Expression", *Physical Review Letters* 97(16) (2006), 168302. <https://doi.org/10.1103/PhysRevLett.97.168302>
- J. Paulsson, "Summing up the noise in gene networks", *Nature* 427 (2004), 415–418, Box 1. <https://doi.org/10.1038/nature02257>
- M. Thattai and A. van Oudenaarden, "Intrinsic noise in gene regulatory networks", *Proceedings of the National Academy of Sciences* 98(15) (2001), 8614–8619, Sec. "Single Gene" (two-stage formula $1 + b/(1+\eta)$ whose $\eta \to 0^+$ limit yields $1 + b$). <https://doi.org/10.1073/pnas.151588598>
