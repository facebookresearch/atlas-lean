# Fano factor of unimolecular birth–death and bursty gene expression

For constitutive production and first-order decay $\emptyset \to X \to \emptyset$, the stationary LNA Lyapunov equation reproduces the exact Poisson Fano factor $\operatorname{Var}(N)/\mathbb{E}[N] = 1$, whereas translational bursting with geometric burst size of mean $b > 0$ inflates the stationary Fano factor to $1 + b$.

**Setting.** Fix constitutive production rate $k_0 > 0$ and first-order degradation rate $\gamma > 0$ in unit volume ($\Omega = 1$).

1. **Constitutive birth–death model:** Reactions $\emptyset \xrightarrow{k_0} X$ (jump $+1$, rate $k_0$) and $X \xrightarrow{\gamma} \emptyset$ (jump $-1$, rate $\gamma x$). The deterministic equilibrium is $x^* = k_0 / \gamma > 0$, with $J = -\gamma < 0$ and $B = k_0 + \gamma x^* = 2 k_0$.
2. **Geometric bursty model:** Bursts arrive at rate $k_m > 0$ with jump size $M \in \mathbb{N}$ distributed geometrically with mean $b > 0$ ($\mathbb{P}(M = m) = \frac{1}{1+b}(\frac{b}{1+b})^m$, so $\mathbb{E}[M] = b$ and $\mathbb{E}[M^2] = b + 2 b^2$), while molecules decay linearly at rate $\gamma x$. The mean steady state is $x^* = k_m b / \gamma > 0$, with $J = -\gamma$ and countable-channel jump-kernel diffusion coefficient

$$B = k_m \sum_{m=0}^\infty m^2\, \mathbb{P}(M = m) + \gamma x^* = k_m\, \mathbb{E}[M^2] + \gamma x^* = 2 k_m b (1 + b).$$

**Theorem (Stationary Fano factor).** Solving the one-dimensional stationary Lyapunov equation $2 J \Sigma^* + B = 0$ gives:

1. For constitutive birth–death: $\Sigma^* = k_0 / \gamma = x^*$, hence **Fano factor** $\Sigma^* / x^* = 1$.
2. For geometric translational bursting with mean burst size $b > 0$: $\Sigma^* = (1 + b)\, x^*$, hence **Fano factor** $\Sigma^* / x^* = 1 + b > 1$.

*Remark.* Because all propensities are affine in $x$, the CME first- and second-moment ODEs close linearly and agree identically with $x^*$ and $\Sigma^*$. In the two-stage mRNA–protein model of Thattai and van Oudenaarden (2001), the stationary Fano factor is $1 + b / (1 + \eta)$ where $\eta = \gamma_p / \gamma_m$ is the protein-to-mRNA decay-rate ratio, recovering $1 + b$ in the fast-mRNA limit $\eta \to 0^+$.

## Depends on

- [Stationary Lyapunov equation of the linear noise approximation](stationary-lyapunov-equation-of-the-linear-noise-approximation.md)
- [First-moment equation of the CME and bimolecular closure discrepancy](cme-first-moment-equation-and-closure-discrepancy.md)

## Proof depends on

- [Stationary Lyapunov equation of the linear noise approximation](stationary-lyapunov-equation-of-the-linear-noise-approximation.md)
- [First-moment equation of the CME and bimolecular closure discrepancy](cme-first-moment-equation-and-closure-discrepancy.md)

## Sources

- V. Shahrezaei and P. S. Swain, "Analytical distributions for stochastic gene expression", *Proceedings of the National Academy of Sciences* 105(45) (2008), 17256–17261, Sec. "A Two-Stage Model of Gene Expression", Eqs. (8)–(9) (negative-binomial steady state with variance $\langle n \rangle (1 + b)$). <https://doi.org/10.1073/pnas.0803850105>
- N. Friedman, L. Cai, and X. S. Xie, "Linking Stochastic Dynamics to Population Distribution: An Analytical Framework of Gene Expression", *Physical Review Letters* 97(16) (2006), 168302. <https://doi.org/10.1103/PhysRevLett.97.168302>
- J. Paulsson, "Summing up the noise in gene networks", *Nature* 427 (2004), 415–418, Box 1. <https://doi.org/10.1038/nature02257>
- M. Thattai and A. van Oudenaarden, "Intrinsic noise in gene regulatory networks", *Proceedings of the National Academy of Sciences* 98(15) (2001), 8614–8619, Sec. "Single Gene" (two-stage formula $1 + b/(1+\eta)$ whose $\eta \to 0^+$ limit yields $1 + b$). <https://doi.org/10.1073/pnas.151588598>
