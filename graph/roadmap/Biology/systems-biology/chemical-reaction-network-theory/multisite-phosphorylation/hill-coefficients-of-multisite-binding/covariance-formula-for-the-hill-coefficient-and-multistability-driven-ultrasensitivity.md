# Covariance formula for the Hill coefficient and multistability-driven ultrasensitivity

**Setting.** A macromolecule has $N$ binding (or phosphorylation) sites; a configuration is $n = (n_1,\dots,n_N) \in \{0,1\}^N$ with $|n| = \sum_i n_i$ occupied sites. At ligand concentration $v > 0$ the configuration has law

$$\pi(n) = \frac{\mu(n)\,v^{|n|}}{Z(v)}, \qquad Z(v) = \sum_n \mu(n)\,v^{|n|},$$

for non-negative weights $\mu$. For a non-negative increasing activity function $a$ on $[0,1]$ the response is $f(v) = \langle a(|n|/N)\rangle_\pi$, and the **Hill coefficient** is

$$\eta_H(v) = v\,\frac{d}{dv}\ln\frac{f(v)}{f(\infty) - f(v)}.$$

The system is ultrasensitive (of order $N$) when $\eta_H$ near the half-maximal concentration grows proportionally to $N$.

**Theorem (Hill coefficient as a covariance).** Let $k^*$ be the largest $k$ with $\mu(n) > 0$ for some $|n| = k$, so $a(k^*/N) = f(\infty)$. Then

$$\eta_H(v) = N\,\frac{\operatorname{Cov}_\pi\big(a(|n|/N),\,|n|/N\big)\,a(k^*/N)}{f(v)\,\big(a(k^*/N) - f(v)\big)},$$

Large Hill coefficients therefore require the fraction of bound sites to have non-vanishing variance at large $N$.

**Theorem (multistability and ultrasensitivity).** Let the number $Y_N$ of bound sites be a density-dependent birth–death process on $\{0,\dots,N\}$ with rates $Nb^{(N)}(k/N)$ and $Nd^{(N)}(k/N)$, where $b^{(N)}$ and $d^{(N)}$ are Lipschitz continuous on $[0,1]$, positive on $(0,1)$, with $b^{(N)}(1)=d^{(N)}(0)=0$ (the standing hypotheses of the source's Section 4), $b^{(N)}$ linear in $v$, $b^{(N)} - d^{(N)} \to F$ and $\ln(d^{(N)}/b^{(N)}) \to \ln r$. Assume moreover that $X_N = Y_N/N$ follows $\dot x = F(x)$ in the limit and that its stationary law $\bar\pi_N$ (of the above form) satisfies a large deviation principle with rate $I(x) = \int_0^x \ln r(u)\,du - \min_{[0,1]}\int_0^{\cdot}\ln r$. Assume also the following variant of the source's Assumption 4:

- (4.1) the minimizers of $I$ are finitely many equilibria $x_1,\dots,x_m$ of $\dot x = F(x)$, and $I(x_i)=0$, $I'(x_i)=0$ and $I''>0$ in a neighbourhood of each $x_i$;
- (4.2) $\int_0^1|\ln r(u)|\,du < \infty$ (27);
- (4.3) the limiting birth and death rates $b$, $d$ satisfy $b(x)/(1-x)\to\ell_{b,0}$ and $d(x)/x\to\ell_{d,0}$ as $x\to0^+$, and $b(x)/(1-x)\to\ell_{b,1}$ and $d(x)/x\to\ell_{d,1}$ as $x\to1^-$, with four positive constants $\ell_{b,0},\ell_{b,1},\ell_{d,0},\ell_{d,1}$;
- (4.4) $r$ is left-continuous on $(0,1)$ and piecewise $C^2$: $r$, $r'$ and $r''$ have finitely many discontinuities in $(0,1)$;
- (4.5) $M = \limsup_{N\to\infty} \max_{1\le j<N}\bigl|\sum_{k=1}^{j}\ln\frac{d^{(N)}(k/N)}{b^{(N)}(k/N)} - \sum_{k=1}^{j}\ln r(k/N)\bigr|$ is finite (28).

For continuous, bounded, strictly increasing $a$:

1. if $I$ attains its minimum at a unique point $x_1$ with $0<x_1<\lim_{N\to\infty}k^*/N$, then $\eta_H(v)/N \to 0$ (monostable systems are not ultrasensitive of order $N$);
2. if at some critical concentration $v_c$ the function $I$ attains its minimum at two or more points and $\bar\pi_N$ converges weakly to a mixture $\sum_i c_i\delta_{x_i}$ of point masses at these minimizers with at least two of the weights $c_i$ positive, then

$$\liminf_{N\to\infty}\frac{\eta_H(v_c)}{N} > 0,$$

so the Hill coefficient grows linearly with $N$ at $v_c$; this gives order-$N$ ultrasensitivity if $v_c$ is a half-maximal concentration.

**Sharp thresholds.** Let $\mu$ be a positive probability measure on $\{0,1\}^N$ and, for $0<p<1$, let $\mu_p(n)=Z_p^{-1}\mu(n)\prod_ip^{n_i}(1-p)^{1-n_i}$ ($Z_p$ normalizing), which is the law $\pi$ above with $v=p/(1-p)$. There is an absolute constant $c>0$, independent of $N$, $\mu$, $A$ and $p$, such that the following holds for every increasing event $A\subseteq\{0,1\}^N$: if $\mu_p$ is monotonic for every $p$ (for every set $J$ of sites, the conditional law on $J$ given the configuration outside $J$ gives increasing events in $J$ a probability that is nondecreasing in that configuration) and some subgroup of the permutations of the $N$ sites acts transitively and leaves both $\mu$ and $A$ invariant, then

$$\frac{d}{dp}\mu_p(A) \ge \frac{c\,\alpha_p}{p(1-p)}\min\{\mu_p(A),1-\mu_p(A)\}\ln N,\qquad \alpha_p=\mu_p(n_i=1)\big(1-\mu_p(n_i=1)\big),$$

where $\alpha_p$ does not depend on $i$ by transitivity. This Friedgut–Kalai-type bound yields switch-like responses as $N$ grows.

## Expansion

Differentiating $\ln f$ and $\ln(f(\infty) - f)$ in $v$ brings down $|n|$ from $v^{|n|}$, so $v f'(v) = \operatorname{Cov}_\pi(a(|n|/N), |n|)$; substituting into the definition gives the covariance formula. In the birth–death picture the large deviation principle makes the stationary law concentrate where $I$ vanishes: with a single minimizer the variance of the fraction of bound sites and the covariance tend to zero, so $\eta_H = o(N)$; at a concentration where two stable equilibria have equal "free energy" and the stationary law keeps a positive share of its mass near each of them, the variance stays of order one, and $\eta_H$ grows like $N$. Allosteric (Monod–Wyman–Changeux-type) phosphorylation models give an explicit binomial mixture with $v_c = 1/\sqrt{\varepsilon}$ and closed-form limits of $\eta_H$ away from $v_c$.

## Sources

- Michaël Dougoud, Christian Mazza and Laura Vinckenbosch, "Ultrasensitivity and sharp threshold theorems for multisite systems", arXiv:1511.03150 (2015), Theorems 1, 2 and 5, Assumption 4, Corollary 12 and Proposition 7, <https://doi.org/10.48550/arXiv.1511.03150>. Published version: Journal of Physics A: Mathematical and Theoretical 50 (2017) 075601, <https://doi.org/10.1088/1751-8121/aa54e3>.
