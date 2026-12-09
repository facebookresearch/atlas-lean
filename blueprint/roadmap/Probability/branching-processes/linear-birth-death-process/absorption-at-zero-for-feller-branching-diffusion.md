# Absorption at zero for Feller's branching diffusion

Let $\gamma>0$, $x\ge0$ and $u^+=\max(u,0)$. Suppose that $X$ is a continuous adapted solution of $dX_t=\sqrt{\gamma X_t^+}\,dB_t$, $X_0=x$, for a Brownian motion $B$ on the same filtered probability space. Set $\tau_0=\inf\{t\ge0:X_t=0\}$, with $\inf\varnothing=\infty$. Then, almost surely on $\{\tau_0<\infty\}$, $X_t=0$ for every $t\ge\tau_0$. In particular, a solution started at zero stays there.

## Proof

The first hit of the closed set $\{0\}$ is a stopping time. Restart $X$ there with the constant zero solution: the resulting process is $Y_t=X_{t\wedge\tau_0}$, since $X_{\tau_0}=0$ whenever the hit is finite. Write $\sigma(u)=\sqrt{\gamma u^+}$. The stopping identity for the Itô integral gives

$$Y_t=x+\int_0^t\mathbf 1_{\{s\le\tau_0\}}\sigma(X_s)\,dB_s=x+\int_0^t\sigma(Y_s)\,dB_s.$$

The integrands agree before the hit and are zero afterwards. Thus $X$ and $Y$ solve the same equation from the same $x$ with the same Brownian motion. The Yamada–Watanabe criterion applies: $|\sigma(u)-\sigma(v)|^2\le\gamma|u-v|$, and $\int_0^1(\gamma r)^{-1}\,dr=\infty$. Pathwise uniqueness makes $X$ and $Y$ indistinguishable, giving absorption for all times after the hit on a single event of probability one.

## Depends on

- [Weak solutions of one-dimensional stochastic differential equations](../../stochastic-calculus/stochastic-differential-equations/gluing-two-weak-solutions-over-a-common-initial.md)

## Proof depends on

- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Localized Itô integral and integrals up to stopping times](../../stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-calculus/stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)

## Sources

- D. A. Dawson, [*Introductory Lectures on Stochastic Population Systems*](https://arxiv.org/pdf/1705.03781), §4.3, p. 41: pathwise uniqueness for Feller's square-root SDE, here with drift $m=0$.
- J. Pitman and M. Winkel, *Squared Bessel processes of positive and negative dimension embedded in Brownian local times*, Electron. Commun. Probab. 23 (2018), no. 74, §1, [open text](https://arxiv.org/pdf/1804.07316), equations (1)–(2) and the paragraph following them: dimension zero has the absorbing continuation at the first hit of zero. Their normalization is $Y=4X/\gamma$.
