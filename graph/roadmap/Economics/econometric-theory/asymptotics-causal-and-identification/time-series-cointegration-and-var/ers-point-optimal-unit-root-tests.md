# Elliott-Rothenberg-Stock power envelope and DF-GLS

Under local-to-unity alternatives the asymptotic Gaussian power envelope for unit-root tests is attained pointwise by point-optimal tests, and GLS detrending at a fixed local alternative gives a Dickey-Fuller test with power close to the envelope.

**Setting.** Let $y_t=\beta^\top z_t+u_t$, $u_t=\alpha u_{t-1}+v_t$, $u_0=O_p(1)$, with $z_t=1$ or $z_t=(1,t)^\top$, and $v_t$ stationary with positive long-run variance $\omega^2$ satisfying a functional central limit theorem. Consider $H_0:\alpha=1$ against $\alpha=1+c/T$, $c<0$. For $\bar c<0$ and $\bar\alpha=1+\bar c/T$, let $S(a)$ be the sum of squared residuals from GLS regression of the quasi-differences $(y_1,y_2-ay_1,\dots)$ on the quasi-differences of $z_t$.

**Theorem (Elliott, Rothenberg and Stock 1996).** (i) For each $c<0$ the asymptotic power of the Gaussian Neyman-Pearson test of $\alpha=1$ against $\alpha=1+c/T$ defines an envelope $\pi(c)$ that no asymptotically level-$\gamma$ invariant test exceeds. (ii) The feasible point-optimal statistic

$$
P_T=\frac{S(\bar\alpha)-\bar\alpha S(1)}{\hat\omega^2},
$$

with $\hat\omega^2$ consistent for $\omega^2$, has a nuisance-free limit and attains $\pi(\bar c)$ at $c=\bar c$. (iii) The DF-GLS test, the augmented Dickey–Fuller t test without deterministic terms (with lag augmentation satisfying the conditions of Elliott, Rothenberg and Stock, or no lags for i.i.d. innovations) applied to $y_t$ GLS-detrended at $\bar c=-7$ (mean) or $\bar c=-13.5$ (trend), has a nuisance-free limit under local alternatives whose power function lies numerically close to the envelope.

## Depends on

None.

## Proof depends on

- [Local-to-unity Ornstein-Uhlenbeck asymptotics of autoregression](local-to-unity-ou-asymptotics.md)

## Expansion

- Derive the Neyman-Pearson statistic in the Gaussian model with deterministic terms and its limit as a functional of an Ornstein-Uhlenbeck process.
- Show that replacing Gaussian innovations by weakly dependent ones and normalizing by $\hat\omega^2$ leaves the limit unchanged.
- Compute the DF-GLS limit under local alternatives and compare power functions with the envelope.

## Sources

- G. Elliott, T. J. Rothenberg and J. H. Stock (1996), [Efficient Tests for an Autoregressive Unit Root](https://doi.org/10.2307/2171846), Econometrica 64(4), 813-836.
