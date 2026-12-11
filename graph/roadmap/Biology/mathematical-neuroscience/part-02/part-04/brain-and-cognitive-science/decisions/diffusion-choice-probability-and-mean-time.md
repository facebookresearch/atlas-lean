# Choice probability and mean time in a diffusion decision

A two-boundary decision model predicts accuracy and time together. With fixed positive drift and an unbiased start, increasing boundary separation makes upper-boundary choices more probable but slows responses on average.

Take the [two-boundary Wiener model](wiener-diffusion-decision-process.md) with separation $a>0$, start $0<z<a$, diffusion scale $s>0$, and constant drift $v\ne0$. Write $T$ for decision time (not response time) and $p$ for the probability of the upper response. Then

$$
p=\frac{1-e^{-2vz/s^2}}{1-e^{-2va/s^2}},\qquad E[T]=\frac{ap-z}{v}.
$$

**Derivation.** For a starting point $x$, the upper-exit probability satisfies the backward equation $(s^2/2)p''(x)+vp'(x)=0$, with boundary values zero and one. Integrating the equation gives the displayed ratio. The mean exit time solves the same boundary-value problem with right-hand side $-1$ and zero values at both boundaries; substituting $(ap(x)-x)/v$ satisfies that equation and both endpoint conditions. For $v=0$, solving the two differential equations directly gives $p=z/a$ and $E[T]=z(a-z)/s^2$; do not evaluate the drifted fractions at zero.

At $z=a/2$, the formulas simplify to $p=(1+e^{-va/s^2})^{-1}$ and $E[T]=(a/(2v))\tanh(va/(2s^2))$ for nonzero drift. With $s=0.1$, $a=0.12$ and $v=0.2$ in seconds-based units, these give $p\approx0.917$ and $E[T]\approx0.250$ seconds. A [nondecision delay](diffusion-model-response-time.md) independent of the boundary crossing adds to this time without changing $p$.

## Depends on

- [Two-boundary Wiener diffusion decision process](wiener-diffusion-decision-process.md)

## Proof depends on

- [Two-boundary Wiener diffusion decision process](wiener-diffusion-decision-process.md)

## Sources

- R. P. P. P. Grasman, E.-J. Wagenmakers and H. L. J. van der Maas, “On the mean and variance of response times under the diffusion model with an application to parameter estimation,” *Journal of Mathematical Psychology* 53 (2009), §§3.1–3.2, Eqs. (5) and (12), for nonzero drift and the exit-probability boundary-value problem.
- R. Ratcliff and F. Tuerlinckx, [“Estimating parameters of the diffusion model”](https://pmc.ncbi.nlm.nih.gov/articles/PMC2474747/), Appendix B, Eq. (B2) (lower absorption probability); R. Bogacz et al., *Psychological Review* 113 (2006), p. 704, Eqs. (5), (8)–(9) (midpoint start).
- G. A. Pavliotis, [*Stochastic Processes and Applications*, ch. 7, §7.2, mean exit time](https://www.zib.de/userpage/donati/SeminarSOSE2024/05/references/Pavliotis2014_chp7.pdf), backward equation for the mean exit time with absorbing boundaries.
