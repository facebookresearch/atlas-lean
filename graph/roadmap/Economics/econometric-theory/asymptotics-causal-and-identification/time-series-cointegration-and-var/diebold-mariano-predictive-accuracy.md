# Diebold-Mariano test of equal predictive accuracy

For a covariance stationary, short-memory loss differential between two forecasts, the sample mean divided by a consistent long-run standard error is asymptotically standard normal under equal expected loss, for arbitrary loss and serially correlated errors.

**Setting.** Let $e_{1t},e_{2t}$ be errors of two forecasts, $g$ a loss function and $d_t=g(e_{1t})-g(e_{2t})$, $t=1,\dots,T$. Assume $d_t$ is covariance stationary with mean $\mu$, absolutely summable autocovariances $\gamma_d(k)$, spectral density at zero

$$
f_d(0)=\frac{1}{2\pi}\sum_{k=-\infty}^\infty\gamma_d(k)>0,
$$

and that $\sqrt{T}(\bar d-\mu)\xrightarrow{d}N(0,2\pi f_d(0))$ (for example under mixing and moment conditions). Let $\hat f_d(0)$ be consistent for $f_d(0)$.

**Theorem (Diebold and Mariano 1995).** Under $H_0:\mu=0$,

$$
S_1=\frac{\bar d}{\sqrt{2\pi\hat f_d(0)/T}}\xrightarrow{d}N(0,1).
$$

No Gaussianity, zero mean, serial independence or contemporaneous independence of the forecast errors and no particular loss function is required. If $\gamma_d(k)=0$ for $|k|\ge h$ and the sample autocovariances at lags $0,\dots,h-1$ are consistent, fixed truncation at lag $h-1$ estimates $f_d(0)$ consistently. Neither the forecast horizon nor optimality alone implies this autocovariance condition.

## Depends on

None.

## Proof depends on

- [Andrews optimal kernel and bandwidth for HAC estimation](andrews-hac-optimal-kernel-bandwidth.md)

## Expansion

- Use the central limit theorem for the stationary short-memory sequence $d_t$.
- Show consistency of the kernel estimator of $f_d(0)$.
- Combine by Slutsky's theorem.

## Sources

- F. X. Diebold and R. S. Mariano (1995), [Comparing Predictive Accuracy](https://doi.org/10.1080/07350015.1995.10524599), Journal of Business and Economic Statistics 13(3), 253-263.
