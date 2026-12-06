# Meyers–Serrin theorem (H = W)

For an arbitrary open set $U \subseteq \mathbb{R}^n$ with no boundary regularity assumptions, smooth functions are globally dense in $W^{k,p}(U)$ whenever $1 \le p < \infty$.

Let $U \subseteq \mathbb{R}^n$ be open, let $k \ge 0$ be an integer, and let $1 \le p < \infty$. For every $u \in W^{k,p}(U)$ there exists a sequence $\{u_m\}_{m=1}^\infty \subset C^\infty(U) \cap W^{k,p}(U)$ such that

$$
\lim_{m \to \infty} \|u_m - u\|_{W^{k,p}(U)} = 0.
$$

Equivalently, the space $H^{k,p}(U)$ defined as the completion of $\{v \in C^\infty(U) : \|v\|_{W^{k,p}(U)} < \infty\}$ coincides with the weak-derivative space $W^{k,p}(U)$. The proof exhausts $U$ by concentric open shells $U_i$, constructs a countable locally finite smooth partition of unity $\{\zeta_i\}_{i=1}^\infty$ subordinate to the shell cover using mollified indicator cutoffs, mollifies each product $\zeta_i u$ with a shell-dependent radius $\varepsilon_i$ small enough that $\operatorname{supp}(\eta_{\varepsilon_i} * (\zeta_i u)) \subset\subset U$ and $\|\eta_{\varepsilon_i} * (\zeta_i u) - \zeta_i u\|_{W^{k,p}(U)} < \delta 2^{-i}$, and sums the locally finite series. The result does not require $u_m$ to extend smoothly to $\overline{U}$, and fails for $p = \infty$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [Local smooth approximation of Sobolev functions by mollification](friedrichs-mollifier-sobolev-approximation.md)
- [Standard Friedrichs mollifier on Euclidean space](standard-mollifier-on-euclidean-space.md)

## Sources

- [N. G. Meyers and J. Serrin, H = W, *Proc. Natl. Acad. Sci. USA* 51 (1964), 1055–1056](https://doi.org/10.1073/pnas.51.6.1055).
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.3.2, Theorem 2 (Global approximation by smooth functions), pp. 265–266.
