# Dwivedi-Chen-Wainwright-Yu theorem: fast mixing of MALA for log-concave targets

The Metropolis-adjusted Langevin algorithm mixes from a warm start in a number of steps polynomial in dimension and condition number and only polylogarithmic in the inverse accuracy. This is exponentially better in the accuracy than the bounds for the unadjusted algorithm, which are polynomial in the inverse accuracy. For fixed dimension, condition number and warmness, the step size below gives a bound of order $\log^{3/2}(1/\delta)$ for the accuracy $\delta\downarrow0$.

**Theorem (Dwivedi–Chen–Wainwright–Yu).** Let $\Pi$ have density $\pi\propto e^{-f}$ on $\mathbb{R}^d$ with $f$ twice differentiable, $mI\preceq\nabla^2f\preceq LI$ for some $0<m\le L$, and $\kappa=L/m$. MALA with step size $h$ proposes $z=x-h\nabla f(x)+\sqrt{2h}\,\xi$, $\xi\sim N(0,I_d)$, and accepts with the Metropolis–Hastings probability. Define, for $s\in(0,\tfrac12]$,

$$
r(s)=2+2\max\Bigl\{\frac{(\log(1/s))^{1/4}}{d^{1/4}},\ \frac{(\log(1/s))^{1/2}}{d^{1/2}}\Bigr\},\qquad w(s)=\min\Bigl\{\frac{1}{r(s)\,L\sqrt{d\kappa}},\ \frac1{Ld}\Bigr\}.
$$

There are universal constants $c,c'$ such that for every $\beta$-warm initial law $\mu_0$ (that is, $\mu_0(A)\le\beta\Pi(A)$ for all $A$) and every $\delta\in(0,1]$, MALA with $h=c\,w(\delta/(2\beta))$ satisfies $\|\mu_0T_h^k-\Pi\|_{TV}\le\delta$ for all

$$
k\ \ge\ c'\log\Bigl(\frac{2\beta}{\delta}\Bigr)\max\Bigl\{d\kappa,\ \sqrt d\,\kappa^{3/2}\,r\Bigl(\frac\delta{2\beta}\Bigr)\Bigr\}.
$$

The second branch dominates when $\kappa\,r^2>d$, so the bound is of order $d\kappa\log(1/\delta)$ only in the regime $\kappa\lesssim d$ (with $r(\delta/2\beta)\le4$ when $\delta/(2\beta)\ge e^{-d}$). As $\delta\downarrow0$ with $d$, $\kappa$ and $\beta$ fixed, $r(\delta/(2\beta))$ grows like $2\sqrt{\log(1/\delta)/d}$, so the second branch dominates and the bound is of order $\kappa^{3/2}\log^{3/2}(1/\delta)$.

## Expansion

Recall the $s$-conductance framework for Markov chains from warm starts. Prove that for the chosen step the MALA proposal from $x$ has acceptance probability bounded below on a high-probability set, using concentration of $\pi$ and second-order Taylor expansions of $f$. Show that proposals from nearby points overlap in total variation, which together with the isoperimetric inequality for log-concave measures yields an $s$-conductance lower bound of order $\sqrt h\sqrt m$. Conclude with the Lovász–Simonovits bound.

## Depends on

- [s-Conductance and M-warm initial distributions](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/s-conductance-and-warm-start-mixing.md)

## Proof depends on

- [s-Conductance and M-warm initial distributions](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/s-conductance-and-warm-start-mixing.md)
- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Sources

- R. Dwivedi, Y. Chen, M. J. Wainwright and B. Yu, *Log-concave sampling: Metropolis-Hastings algorithms are fast*, Journal of Machine Learning Research 20(183) (2019), 1–42, Theorem 1, [https://jmlr.org/papers/v20/19-306.html](https://jmlr.org/papers/v20/19-306.html).
