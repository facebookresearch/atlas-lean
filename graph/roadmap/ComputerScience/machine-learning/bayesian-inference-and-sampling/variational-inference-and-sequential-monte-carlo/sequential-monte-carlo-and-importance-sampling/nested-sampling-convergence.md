# Chopin-Robert convergence of nested sampling

With i.i.d. initial live points, exact constrained prior draws and a fixed cutoff on the prior volume, nested sampling estimates the part of the evidence above the cutoff with Gaussian error of order the inverse square root of the number of live points; the evidence below the cutoff is a separate truncation error.

**Theorem (Chopin–Robert).** Let $\pi$ be a prior and $L\ge0$ a likelihood with $Z=\int L\,d\pi\in(0,\infty)$. Assume the survival function $l\mapsto\pi(L>l)$ is continuous and strictly decreasing on the range of $L$ (no atoms or plateaus), and let $\varphi:(0,1)\to[0,\infty)$ be its inverse, so $\pi(L>\varphi(x))=x$ and $Z=\int_0^1\varphi(x)\,dx$. Nested sampling starts from $N$ live points drawn i.i.d. from $\pi$, removes at step $i$ the live point with the smallest likelihood $L_i$ and replaces it by an exact draw from $\pi$ restricted to $\{L>L_i\}$. Fix $\varepsilon\in(0,1)$, stop at $j=\lceil N\log(1/\varepsilon)\rceil$, set $x_i=e^{-i/N}$, and let

$$
\hat Z=\sum_{i=1}^{j}(x_{i-1}-x_i)L_i,\qquad Z_\varepsilon=\int_\varepsilon^1\varphi(x)\,dx .
$$

If $\varphi$ is twice continuously differentiable on $[\varepsilon,1]$ with bounded first two derivatives there, then

$$
\sqrt N\,(\hat Z-Z_\varepsilon)\Longrightarrow N(0,V),\qquad V=-\iint_{[\varepsilon,1]^2}s\varphi'(s)\,t\varphi'(t)\log(s\vee t)\,ds\,dt ,
$$

and $\sqrt N(\log\hat Z-\log Z_\varepsilon)\Rightarrow N(0,V/Z_\varepsilon^2)$.

The truncation error $Z-Z_\varepsilon=\int_0^\varepsilon\varphi$ does not depend on $N$; it vanishes only as $\varepsilon\to0$, so the central limit theorem is centred at $Z_\varepsilon$, not at $Z$. The true volumes satisfy $X_i=\prod_{k\le i}t_k$ with $t_k$ i.i.d. $\mathrm{Beta}(N,1)$, and the deterministic grid $e^{-i/N}$ is their law-of-large-numbers approximation.

## Expansion

Show that the likelihood values satisfy $L_i=\varphi(X_i)$ with $X_i=\prod_{k\le i}t_k$, using the exact constrained draws and the continuity and strict monotonicity of the survival function. Decompose $\hat Z-Z_\varepsilon$ into the deterministic Riemann-sum error of $\varphi$ on the grid $x_i$ over $[x_j,1]$, of order $N^{-1}$ by the bounded derivative, and the stochastic term $\eta_N=\sum_{i\le j}(x_{i-1}-x_i)\{\varphi(X_i)-\varphi(x_i)\}$. Write $\log X_i$ as a sum of i.i.d. centred exponentials plus $-i/N$, apply the functional central limit theorem to the rescaled random walk, linearize $\varphi$ by Taylor's theorem and compute the variance of the resulting Gaussian integral, which gives $V$; apply the delta method for the log scale.

## Depends on

- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Proof depends on

- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Sources

- N. Chopin and C. P. Robert, *Properties of nested sampling*, Biometrika 97(3) (2010), 741–755, <https://doi.org/10.1093/biomet/asq021>.
- J. Skilling, *Nested sampling for general Bayesian computation*, Bayesian Analysis 1(4) (2006), 833–859, <https://doi.org/10.1214/06-BA127>.
