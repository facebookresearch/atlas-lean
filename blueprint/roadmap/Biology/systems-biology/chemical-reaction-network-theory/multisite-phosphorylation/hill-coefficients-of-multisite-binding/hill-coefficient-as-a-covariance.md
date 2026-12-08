# Hill coefficient as a covariance

How does the Hill coefficient of a multisite binding system relate to the statistics of the number of bound sites? This page expresses the Hill coefficient of a multisite binding process at equilibrium through moments of the law of its configurations.

**Setting.** A macromolecule has $N$ binding (or phosphorylation) sites; a configuration is $n = (n_1,\dots,n_N) \in \{0,1\}^N$ with $|n| = \sum_i n_i$ occupied sites. At ligand concentration $v > 0$ the configuration has law

$$\pi(n) = \frac{\mu(n)\,v^{|n|}}{Z(v)}, \qquad Z(v) = \sum_n \mu(n)\,v^{|n|},$$

for non-negative weights $\mu$. For a non-negative increasing activity function $a$ on $[0,1]$ the response is $f(v) = \langle a(|n|/N)\rangle_\pi$, the average of $a(|n|/N)$ under $\pi$, and the **Hill coefficient** is

$$\eta_H(v) = v\,\frac{d}{dv}\ln\frac{f(v)}{f(\infty) - f(v)},$$

where $f(\infty) = \lim_{v\to\infty} f(v)$. For functions $X$, $Y$ of the configuration, $\operatorname{Cov}_\pi(X,Y) = \langle XY\rangle_\pi - \langle X\rangle_\pi\langle Y\rangle_\pi$ is their covariance under $\pi$.

**Theorem.** Let $k^*$ be the largest $k$ with $\mu(n) > 0$ for some $|n| = k$, so $a(k^*/N) = f(\infty)$. Then

$$\eta_H(v) = N\,\frac{\operatorname{Cov}_\pi\big(a(|n|/N),\,|n|/N\big)\,a(k^*/N)}{f(v)\,\big(a(k^*/N) - f(v)\big)}.$$

## Expansion

Differentiating $\ln f$ and $\ln(f(\infty) - f)$ in $v$ brings down $|n|$ from $v^{|n|}$, so $v f'(v) = \operatorname{Cov}_\pi(a(|n|/N), |n|)$; substituting into the definition gives the covariance formula.

## Sources

- Michaël Dougoud, Christian Mazza and Laura Vinckenbosch, "Ultrasensitivity and sharp threshold theorems for multisite systems", arXiv:1511.03150 (2015), Theorem 1, <https://doi.org/10.48550/arXiv.1511.03150>. Published version: Journal of Physics A: Mathematical and Theoretical 50 (2017) 075601, <https://doi.org/10.1088/1751-8121/aa54e3>.
