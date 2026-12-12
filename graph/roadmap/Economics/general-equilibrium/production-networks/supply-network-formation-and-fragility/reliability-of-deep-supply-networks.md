# Reliability of deep supply networks

Fix integers $m \ge 2$ and $n \ge 2$, and for $x \in [0, 1]$ let

$$R_x(r) = \bigl(1 - (1 - xr)^n\bigr)^m, \qquad r \in [0, 1].$$

Define $r_0(x) = 1$ and $r_d(x) = R_x(r_{d-1}(x))$ for $d \ge 1$. Let $\mu_\tau$ be probability measures on $\mathbb{Z}_{\ge0}$ with $\mu_\tau([\tau, \infty)) \ge 1 - 1/\tau$, and let $\rho(x, \mu_\tau) = \sum_d\mu_\tau(d)\,r_d(x)$.

**Theorem.**

1. For each $x$, $r_d(x)$ decreases in $d$ to the largest fixed point $r^*(x)$ of $R_x$ in $[0, 1]$, and $\rho(x, \mu_\tau) \to r^*(x)$ as $\tau \to \infty$.
2. There exist $x_{\mathrm{crit}}, r_{\mathrm{crit}} > 0$ such that $\rho(x, \mu_\tau) \to 0$ as $\tau \to \infty$ for every $x < x_{\mathrm{crit}}$, and $\rho(x, \mu_\tau) > r_{\mathrm{crit}}$ for every $x > x_{\mathrm{crit}}$ and all large enough $\tau$.

**Proof.**

1. $R_x$ is continuous and nondecreasing on $[0, 1]$, with values in $[0, 1]$.
    - *Monotone limit.* $r_1 = R_x(1) \le 1 = r_0$, and by induction $r_{d+1} = R_x(r_d) \le R_x(r_{d-1}) = r_d$. The decreasing sequence converges to some $\bar r$, and continuity gives $R_x(\bar r) = \bar r$.
    - *Largest fixed point.* For any fixed point $s \in [0, 1]$, induction gives $s = R_x(s) \le R_x(r_d) = r_{d+1}$ from $s \le r_d$, so $s \le \bar r$. Hence $\bar r = r^*(x)$.
    - *Averages.* Since $r^* \le r_d \le 1$, we have

        $$|\rho(x, \mu_\tau) - r^*| \le \mu_\tau([0, \tau)) + \sup_{d \ge \tau}(r_d - r^*) \le 1/\tau + (r_\tau - r^*) \to 0.$$

2. Let $s = n^{-m/(m-1)}$ and $x_{\mathrm{crit}} = \inf\{x : r^*(x) > 0\}$.

    *Monotonicity.* $R_x(r)$ is nondecreasing in $x$. So for $x \le x'$, $r^*(x) = R_x(r^*(x)) \le R_{x'}(r^*(x))$. The iteration of $R_{x'}$ from $1$ stays above $r^*(x)$, by the same induction as in part 1, so $r^*(x') \ge r^*(x)$.

    *The lower bound.* By Bernoulli's inequality, $1 - (1 - xr)^n \le nxr \le nr$, so $R_x(r) \le (nr)^m$. If $0 < r < s$, then $(nr)^m = n^mr^{m-1}r < r$, so $r$ is not a fixed point.

    *The lower bound on $x_{\mathrm{crit}}$.* If $x < 1/n$, then for $r \in (0, 1]$, $R_x(r) \le (nxr)^m < r$, using $nx < 1$ and $m \ge 2$. So $r^*(x) = 0$ and $x_{\mathrm{crit}} \ge 1/n$.

    *The upper bound.* At $x = 1$, $R_1(1) = 1$, so $r^*(1) = 1$ and $x_{\mathrm{crit}} \le 1$.

    *Conclusion.* For $x < x_{\mathrm{crit}}$, $r^*(x) = 0$ by the definition of the infimum and monotonicity, so $\rho(x, \mu_\tau) \to 0$ by part 1. For $x > x_{\mathrm{crit}}$, some $x' \in [x_{\mathrm{crit}}, x)$ has $r^*(x') > 0$, so $r^*(x) \ge r^*(x') > 0$ and hence $r^*(x) \ge s$. Since $r_d(x) \ge r^*(x)$ for every $d$, $\rho(x, \mu_\tau) \ge s$ for every $\tau$. So part 2 holds with this $x_{\mathrm{crit}} \ge 1/n > 0$ and $r_{\mathrm{crit}} = s/2$. ∎

For a regular network the source's functionality probabilities satisfy $\tilde\rho(x, d) = r_d(x)$; see [production equilibrium on a realized supply network](production-equilibrium-on-a-realized-supply-network.md).

## Depends on

- [Supply network with specific sourcing](supply-network-with-specific-sourcing.md)

## Proof depends on

None.

## Sources

- M. Elliott, B. Golub and M. V. Leduc, "Supply network formation and fragility", *American Economic Review* 112(8):2701–2747, 2022, <https://doi.org/10.1257/aer.20210220>: Section 3.1.1 (deep supply networks), Section 3.3, Proposition 1 and Figures 3–4, and Appendix C.1 (Proposition 5 and Lemma 6, the shape of the reliability correspondence). Locators are to the working paper printed October 9, 2020, with page numbers as printed. Pages 8, 10–12 and 40–44.
