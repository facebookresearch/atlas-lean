# Feller condition for the square-root short rate

A mean-reverting square-root short rate started above zero never reaches zero exactly when twice the drift at zero dominates the squared volatility; otherwise it hits zero almost surely and is reflected back instantaneously.

**Setting.** Let $r$ solve $\mathrm{d}r_t=\kappa(\theta-r_t)\,\mathrm{d}t+\sigma\sqrt{r_t^+}\,\mathrm{d}W_t$ with $\kappa,\theta,\sigma>0$ and $r_0>0$; it has a unique strong solution, which stays nonnegative. Let $\tau_0=\inf\{t\ge0:r_t=0\}$.

**Theorem (Feller 1951).** If $2\kappa\theta\ge\sigma^2$, then $\mathbb{P}(\tau_0<\infty)=0$. If $2\kappa\theta<\sigma^2$, then $\mathbb{P}(\tau_0<\infty)=1$, the point $0$ is instantaneously reflecting, and

$$
\int_0^\infty\mathbf{1}_{\{r_t=0\}}\,\mathrm{d}t=0\quad\text{almost surely}.
$$

## Expansion

- Compute the scale density $s'(x)=x^{-2\kappa\theta/\sigma^2}e^{2\kappa x/\sigma^2}$ on $(0,\infty)$.
- Feller's test: $\int_{0+}s'(x)\,\mathrm{d}x=\infty$ exactly when $2\kappa\theta/\sigma^2\ge1$, so zero is inaccessible; infinity is never reached because of mean reversion.
- In the accessible case, recurrence gives $\tau_0<\infty$ almost surely; the positive drift $\kappa\theta$ at zero and the occupation-time formula give instantaneous reflection and zero time at zero.

## Depends on

- [Cox-Ingersoll-Ross square-root bond price](cir-square-root-bond-price.md)

## Proof depends on

None.

## Sources

- [W. Feller, Two singular diffusion problems, Annals of Mathematics 54 (1951), 173-182](https://doi.org/10.2307/1969318)
