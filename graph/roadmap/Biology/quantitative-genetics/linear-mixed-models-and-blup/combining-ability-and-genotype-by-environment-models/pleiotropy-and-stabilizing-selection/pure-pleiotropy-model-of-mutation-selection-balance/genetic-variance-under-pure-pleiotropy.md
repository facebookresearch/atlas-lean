# Genetic variance under pure pleiotropy

In the [pure-pleiotropy model](stationary-cumulants-under-pure-pleiotropy.md), let $m$ be the probability law of mutation effects $(X, Z)$, with $X > 0$ almost surely and $m$ symmetric under $z \mapsto -z$; write $S = 1 - e^{-X}$ and let the Poisson mutation mean $n\mu$ be strictly positive. Let $f_\tau$ be the probability law of $(X, Z)$ in generation $\tau$, with $X \ge 0$ almost surely, starting from $f_0 = \delta_{(0,0)}$; each generation reweights $f_\tau$ by $e^{-x}$ (normalised) and adds an independent Poisson($n\mu$) number of independent effects with law $m$. For a law $F$, write $V(F) \in [0, \infty]$ for the variance of $Z + Z'$, where $(X, Z)$ and $(X', Z')$ are independent with law $F$, and let $V_G = \sup_\tau 2\operatorname{Var}_{f_\tau}(Z)$. Expectations and variances take values in $[0, \infty]$. Then:

1. For every $\tau$, $f_\tau$ is symmetric under $z \mapsto -z$, its trait mean is $0$ whenever $Z$ is integrable, $\operatorname{Var}_{f_\tau}(Z) = \mathbb{E}_{f_\tau}[Z^2]$ and $V(f_\tau) = 2\operatorname{Var}_{f_\tau}(Z)$. Both $\operatorname{Var}_{f_\tau}(Z)$ and $V(f_\tau)$ are nondecreasing in $\tau$, and $V(f_\tau) \to V_G$.
2. $V_G = 2n\mu\,\mathbb{E}_m[Z^2/S]$, so $V_G < \infty$ if and only if $\mathbb{E}_m[Z^2/S] < \infty$.
3. If $S$ and $Z$ are independent under $m$, then $\mathbb{E}_m[Z^2/S] = \mathbb{E}_m[Z^2]\,\mathbb{E}_m[1/S]$ and $V_G = \dfrac{2n\mu}{\bar s_H}\,\mathbb{E}_m[Z^2]$, where $\bar s_H = (\mathbb{E}_m[1/S])^{-1}$ is the harmonic mean selection coefficient; if moreover $0 < \mathbb{E}_m[Z^2] < \infty$, then $V_G < \infty$ if and only if $\bar s_H > 0$, and $V_G = \infty$ when $\bar s_H = 0$.
4. Let $(X, Z, U)$ be jointly distributed with $(X, Z) \sim m$, $U$ independent of $S$ and $\mathbb{E}[U^2] < \infty$, and let $k \ge 0$. If $|Z| \le k\sqrt{S}\,|U|$ almost surely, then $V_G \le 2n\mu\,k^2\,\mathbb{E}[U^2] < \infty$. If $\mathbb{E}_m[Z^2] < \infty$ and, for some $\epsilon > 0$, $|Z| \le k\sqrt{S}\,|U|$ almost surely on $\{S < \epsilon\}$, then $V_G \le 2n\mu\,(k^2\,\mathbb{E}[U^2] + \mathbb{E}_m[Z^2]/\epsilon) < \infty$.
5. If $f_\tau$ converges weakly to a probability law $f$, then $f$ is symmetric under $z \mapsto -z$, its trait mean is $0$ whenever $Z$ is integrable, $\operatorname{Var}_f(Z) = \mathbb{E}_f[Z^2] = n\mu\,\mathbb{E}_m[Z^2/S]$ and $V(f) = 2\operatorname{Var}_f(Z) = V_G$. If moreover $\mathbb{E}_f[e^{vZ}] < \infty$ for all $v$ in a neighbourhood of $0$, the cumulant $\kappa_{0,2}$ of $f$ (the $(0, 2)$ mixed derivative of its cumulant generating function at the origin) equals $\operatorname{Var}_f(Z)$ and $n\mu\,\mathbb{E}_m[Z^2/S]$, and $V_G = 2\kappa_{0,2}$.

## Expansion

Statement prerequisites:

- [Stationary cumulants of trait and log-fitness under pure pleiotropy](stationary-cumulants-under-pure-pleiotropy.md)

## Remarks

The source's claims beyond the statement above. Johnson and Barton (2005), Appendix A(a)(i), after (A16): $V_G$ is finite exactly when the selection coefficients are distributed with a harmonic mean that is not zero; after (A 18): the condition need only hold near the origin, as splitting $E_m(\cdot)$ into the parts with $s<\epsilon$ and with $s\ge\epsilon$, for any small $\epsilon>0$, and noting that the second expectation can never be infinite shows; Appendix A(a): the source argues that some earlier models behave badly only because a restricted family of distributions was considered, not because the pure pleiotropy model itself, $m(s, z)$ being continuous, is at fault. The statement above adds the conditions $n\mu > 0$, $0 < \mathbb{E}_m[Z^2] < \infty$ and $\mathbb{E}_m[Z^2] < \infty$, and the factor $2n\mu$ in the bound, which (A 18) prints as $V_G = E_m(Z^2/S) \le k^2 E(U^2)$.

## Sources

- T. Johnson and N. Barton, Theoretical models of selection and mutation on quantitative traits, *Phil. Trans. R. Soc. B* 360 (2005), 1411–1425, <https://doi.org/10.1098/rstb.2005.1667>, PMCID PMC1569515 (Appendix A(a)(i), Equations A15–A18).
