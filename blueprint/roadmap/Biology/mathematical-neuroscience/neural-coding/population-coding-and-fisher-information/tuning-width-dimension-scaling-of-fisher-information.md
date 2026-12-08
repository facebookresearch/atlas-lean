# Zhang–Sejnowski tuning-width dimension scaling of population Fisher information

In a uniform continuum population of independent Poisson neurons with isotropic Gaussian tuning curves in $D$ stimulus dimensions, Fisher information scales as $\sigma^{D - 2}$, so narrower tuning improves coding in one dimension, is neutral in two, and degrades coding in three or more.

**Theorem.** Consider a uniform continuum population of independent Poisson neurons with preferred stimuli distributed at constant density $\rho > 0$ across $\mathbb{R}^D$ ($D \ge 1$), exposure $T > 0$, and isotropic Gaussian tuning curves

$$
f_c(s) = F \exp\!\left(-\frac{\|s - c\|_2^2}{2\sigma^2}\right), \qquad F > 0,\; \sigma > 0.
$$

Then the continuum Fisher information matrix at every stimulus $s \in \mathbb{R}^D$ is isotropic and equals

$$
\mathcal{I}_F(s) = \rho T \int_{\mathbb{R}^D} \frac{\nabla f_c(s)\, \nabla f_c(s)^\top}{f_c(s)}\, dc = \rho F T\, (2\pi)^{D/2}\, \sigma^{D - 2}\, I_D.
$$

Consequently, holding $\rho, F, T$ fixed and varying the tuning width $\sigma > 0$:

1. for $D = 1$, Fisher information scales as $\sigma^{-1}$ (sharper tuning strictly increases accuracy);
2. for $D = 2$, Fisher information equals $2\pi \rho F T$ (strictly independent of $\sigma$);
3. for $D \ge 3$, Fisher information scales as $\sigma^{D - 2}$ (broader tuning strictly increases accuracy).

**Derivation.** For each coordinate $k$, $\partial_{s_k} f_c(s) = -((s_k - c_k)/\sigma^2) f_c(s)$, so

$$
\frac{(\partial_{s_k} f_c)(\partial_{s_\ell} f_c)}{f_c} = \frac{(s_k - c_k)(s_\ell - c_\ell)}{\sigma^4}\, F\, e^{-\|s - c\|_2^2/(2\sigma^2)}.
$$

Integrating over $c \in \mathbb{R}^D$ via $u = s - c$ gives $0$ for $k \ne \ell$ by oddness, while for $k = \ell$ the product of Gaussian integrals equals $\sigma^{-4}(\sqrt{2\pi}\sigma^3)(\sqrt{2\pi}\sigma)^{D-1}$, simplifying to $(2\pi)^{D/2}\sigma^{D-2}$.

## Depends on

- [Fisher information of an independent Poisson neural population](independent-poisson-population-fisher-information.md)

## Proof depends on

- [Fisher information of an independent Poisson neural population](independent-poisson-population-fisher-information.md)

## Sources

- K. Zhang and T. J. Sejnowski, "Neuronal tuning: to sharpen or broaden?," *Neural Computation* 11(1) (1999), 75–84, Eqs. (2.4)–(2.7). <https://doi.org/10.1162/089976699300016809>
