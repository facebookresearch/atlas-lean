# Bourgain's multi-frequency maximal inequality

The $\ell^2(\mathbb{Z})$ maximal operator formed by summing dyadic frequency localizations centered at $M$ well-separated frequencies grows only polylogarithmically in $M$, at rate $(\log(M + 2))^2$.

Let $M \ge 1$, let $\Theta = \{\theta_1, \dots, \theta_M\} \subset \mathbb{T}$ (where $\mathbb{T} = \mathbb{R}/\mathbb{Z}$) be a finite set of frequencies separated by at least $\delta > 0$ (meaning $\|\theta_m - \theta_{m'}\|_{\mathbb{R}/\mathbb{Z}} \ge \delta$ for $m \neq m'$), and let $\chi \in C_c^\infty((-1/4, 1/4))$ be a smooth bump with $|\chi|\le 1$, equal to $1$ on $[-1/8, 1/8]$. Write $[u]$ for the representative of $u\in\mathbb T$ in $[-1/2,1/2)$.

For integers $k \ge 1$ such that $2^{-k} \le \delta / 4$, define the multi-frequency Fourier multiplier operator $T_k$ on $\ell^2(\mathbb{Z})$ by

$$\widehat{T_k f}(\xi) = \sum_{m=1}^M \chi\bigl(2^k [\xi - \theta_m]\bigr) \widehat{f}(\xi), \qquad \xi \in \mathbb{T}.$$

Then there exists a constant $C = C(\chi) > 0$, independent of $M$, $\Theta$, and $\delta$, such that for every $f \in \ell^2(\mathbb{Z})$,

$$\left\| \sup_{k : 2^{-k} \le \delta/4} |T_k f| \right\|_{\ell^2(\mathbb{Z})} \le C \bigl(\log(M + 2)\bigr)^2 \|f\|_{\ell^2(\mathbb{Z})}.$$

Because the $M$ bumps have disjoint supports, single-scale Plancherel gives norm $1$; the naive triangle inequality loses a factor $M$, while Plancherel orthogonality plus Cauchy–Schwarz still loses $M^{1/2}$. Bourgain's polylogarithmic bound (proved via metric entropy in $L^2$) is small enough to be absorbed by Hua's decay $q^{-1/d + \varepsilon}$ for $0<\varepsilon<1/d$ over dyadic blocks of denominators $q \sim 2^s$.

## Depends on

None.

## Proof depends on

- [Poisson summation formula for functions with power decay](../../../../../Analysis/harmonic-analysis/fourier-series/poisson-summation-formula.md)

## Expansion

Decompose Bourgain's multi-frequency maximal theorem into: (1) reduction from $\mathbb{Z}$ to $\mathbb{R}$ via sampling/Poisson summation, (2) the $L^2$ metric-entropy (Dudley-type) inequality bounding the covering numbers of $\{T_k f : k \in \Lambda\}$ at each $\ell^2$ scale, (3) Bourgain's $\ell^2$ oscillation/maximal lemma assembling entropy bounds across scales, and (4) the dyadic denominator-level assembly summing $2^{-s/d + s\varepsilon} (s + 1)^2$ over $s \ge 1$ for $0<\varepsilon<1/d$.

## Sources

- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §4, Lemma 4.11, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
