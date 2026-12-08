# Nearly unstable Hawkes processes

A sequence of Hawkes processes $N^T$ on $[0, T]$ with baselines $\mu_T > 0$ and kernels $\varphi_T = a_T\varphi$ ($a_T \in (0, 1)$, $a_T \to 1$, $\varphi \ge 0$, $\|\varphi\|_1 = 1$) is *nearly unstable and heavy tailed* with index $\alpha \in (0, 1)$ when $\lim_{x \to \infty} \alpha x^\alpha (1 - F(x)) = K > 0$ where $F(x) = \int_0^x \varphi(s)\,ds$ (Assumption 1) and, with $\delta = K\Gamma(1 - \alpha)/\alpha$, there are constants $\lambda, \mu^* > 0$ such that $\lim_{T \to \infty} T^\alpha(1 - a_T) = \lambda\delta$ and $\lim_{T \to \infty} T^{1 - \alpha}\mu_T = \mu^*\delta^{-1}$ (Assumption 2), with rescaled counting, integrated-intensity and martingale processes $(X^T, \Lambda^T, Z^T)$ on $[0, 1]$.

## Idea

Each jump raises the intensity through the kernel, so the process excites itself, and $\|\varphi\|_1$ measures the strength of this
feedback. Letting $\|\varphi_T\|_1 = a_T \uparrow 1$ at a rate tied to the tail of the kernel, and rescaling time by $T$, gives the
sequences on this card; Jaisson and Rosenbaum study the limits of the rescaled processes (see Sources).

## Statements

- [Nearly unstable heavy-tailed Hawkes sequence](nearly-unstable-heavy-tailed-hawkes-sequence.md)
- [Hawkes process](hawkes-process.md)

## Sources

- T. Jaisson and M. Rosenbaum, "Rough fractional diffusions as scaling limits of nearly unstable heavy tailed Hawkes processes", *The Annals of Applied Probability* 26(5):2860–2882, 2016, <https://doi.org/10.1214/15-aap1164>, Sections 2 and 3.2.
