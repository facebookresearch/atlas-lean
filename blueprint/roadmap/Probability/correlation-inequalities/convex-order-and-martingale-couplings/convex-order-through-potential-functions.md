# Convex order, measure order and convergence through potential functions

For $\mu, \nu$ in the set $\mathcal M$ of the page on [convex order for finite measures](convex-order-of-finite-measures.md), with [potential functions](potential-functions-of-measures.md) $u_\mu, u_\nu$:

1. if $\mu$ and $\nu$ have the same mass, $\mu \preceq_C \nu$ if and only if $u_\mu \le u_\nu$;
2. $\mu \le \nu$ if and only if $u_\nu - u_\mu$ is convex;
3. let $(\mu_n)$ be a sequence in $\mathcal M$ with common mass $k$ and barycenter $m$. If $\mu_n \to \mu$ weakly in $\mathcal M$ (weakly, with convergence of first moments), then $u_{\mu_n} \to u_\mu$ pointwise. Conversely, if $(\mu_n)$ is uniformly integrable, that is $\sup_n \int_{\{|y| > R\}} |y|\,d\mu_n(y) \to 0$ as $R \to \infty$, and $(u_{\mu_n})$ converges pointwise to the potential function of some $\mu' \in \mathcal M$, then $\mu_n \to \mu'$ weakly in $\mathcal M$.

## Depends on

- [Potential functions of measures with finite first moment](potential-functions-of-measures.md)

## Proof depends on

- [Potential functions of measures with finite first moment](potential-functions-of-measures.md)
- [Elementary relations in the convex order](elementary-relations-in-the-convex-order.md)
- [Kantorovich–Rubinstein formula](../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [The Wasserstein distance metrizes weak convergence in $P_p$](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-convergence/tendsto-wasserstein-iff.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Proof

Write $k$ for the common mass where it occurs; for $k = 0$ every statement is trivial, so let $k > 0$. By the [potential-function page](potential-functions-of-measures.md), $u_\mu(x) - k|x - m_\mu| \to 0$ at $\pm\infty$, where $m_\mu$ is the barycenter.

*Part 1.* If $\mu \preceq_C \nu$, then $u_\mu \le u_\nu$ because $y \mapsto |y - x|$ is convex. Conversely let $u_\mu \le u_\nu$, with $\mu$ and $\nu$ of the same mass $k$. Comparing the asymptotics at $+\infty$ and $-\infty$ gives $m_\mu \ge m_\nu$ and $m_\mu \le m_\nu$, so $\mu$ and $\nu$ also have the same barycenter. For $\rho \in \{\mu, \nu\}$ write $C_\rho(t) = \int (y - t)^+\,d\rho(y)$ and $P_\rho(t) = \int (t - y)^+\,d\rho(y)$. Since $|y - t| = 2(y - t)^+ - (y - t) = 2(t - y)^+ + (y - t)$,

$$2C_\rho(t) = u_\rho(t) - kt + \int y\,d\rho(y), \qquad 2P_\rho(t) = u_\rho(t) + kt - \int y\,d\rho(y),$$

so $C_\mu \le C_\nu$ and $P_\mu \le P_\nu$. By part 2 of the [elementary relations](elementary-relations-in-the-convex-order.md) it suffices to show $\int g\,d\mu \le \int g\,d\nu$ for every convex $g$ of linear growth; such $g$ is integrable against $\mu$ and $\nu$. Let $m \ge 0$ be the Lebesgue–Stieltjes measure of the right derivative $D^+g$, and fix $\rho \in \{\mu, \nu\}$.

- The representation of convex payoffs by call prices, applied to $g$ and to $\rho$ restricted to $[0, \infty[$, gives

    $$\int_{[0, \infty[} g\,d\rho = g(0)\rho([0, \infty[) + D^+g(0) C_\rho(0) + \int_{]0, \infty[} C_\rho\,dm;$$

    for $t \ge 0$ the call price of the restriction at $t$ is $C_\rho(t)$, and its mean is $C_\rho(0)$.

- Applied to $h(y) = g(-y)$, which is convex on $\mathbb R$, and to the image $\check\rho$ of $\rho$ restricted to $]-\infty, 0[$ under $y \mapsto -y$, it gives

    $$\int_{]-\infty, 0[} g\,d\rho = g(0)\rho(]-\infty, 0[) - D^-g(0) P_\rho(0) + \int_{]-\infty, 0[} P_\rho\,dm;$$

    here $D^+h(0) = -D^-g(0)$, the call price of $\check\rho$ at $t > 0$ is $P_\rho(-t)$, its mean is $P_\rho(0)$, and the measure of $D^+h$ on $]0, \infty[$ is the image of $m$ on $]-\infty, 0[$.

Adding, and using $D^+g(0) = D^-g(0) + m(\{0\})$ and $C_\rho(0) - P_\rho(0) = \int y\,d\rho(y)$,

$$\int g\,d\rho = g(0)k + D^-g(0)\int y\,d\rho(y) + m(\{0\})\,C_\rho(0) + \int_{]0, \infty[} C_\rho\,dm + \int_{]-\infty, 0[} P_\rho\,dm.$$

The first two terms are the same for $\mu$ and $\nu$, and the others increase with $C_\rho$ and $P_\rho$ since $m \ge 0$, so $\int g\,d\mu \le \int g\,d\nu$.

*Part 2.* Let $g = u_\nu - u_\mu$, with masses $k_\mu, k_\nu$. By the potential-function page, $(u_\mu)'_+(x) = 2\mu(]-\infty, x]) - k_\mu$ and likewise for $\nu$, so $g'_+(x) = 2(\nu - \mu)(]-\infty, x]) - (k_\nu - k_\mu)$ and $g'_+(b) - g'_+(a) = 2(\nu(]a, b]) - \mu(]a, b]))$ for $a < b$. As a difference of convex functions, $g$ is absolutely continuous on bounded intervals with $g(y) - g(x) = \int_x^y g'_+(t)\,dt$, so $g$ is convex exactly when $g'_+$ is nondecreasing: a convex function has a nondecreasing right derivative, and an integral of a nondecreasing function is convex. Hence $g$ is convex exactly when $\nu(]a, b]) \ge \mu(]a, b])$ for all $a < b$. This holds when $\nu \ge \mu$. Conversely, if it holds, then $\nu(U) \ge \mu(U)$ for every open $U \subseteq \mathbb R$, which is a countable disjoint union of open intervals, each an increasing union of half-open intervals; for a Borel set $A$, outer regularity of the finite measure $\mu + \nu$ gives open $U_n \supseteq A$ with $(\mu + \nu)(U_n \setminus A) \to 0$, so $\nu(A) - \mu(A) = \lim_n (\nu(U_n) - \mu(U_n)) \ge 0$.

*Part 3.* If $\mu_n \to \mu$ weakly with convergence of first moments, then the normalized measures converge in $W_1$, and since $y \mapsto |y - x|$ is $1$-Lipschitz, the Kantorovich–Rubinstein formula gives $|u_{\mu_n}(x) - u_\mu(x)| \le k\, W_1(\mu_n/k, \mu/k) \to 0$; so the limit of the potentials is $u_\mu$, and $\mu' = \mu$ by the uniqueness in the potential-function page. Conversely let $u_{\mu_n} \to u_{\mu'}$ pointwise, with $\mu'$ of mass $k'$ and barycenter $m'$. Jensen's inequality gives $u_{\mu_n}(x) \ge k|x - m|$, so $u_{\mu'} \ge k|x - m|$ and $k' \ge k$; the right derivatives of $u_{\mu_n}$ lie in $[-k, k]$, so those of the limit do too and $k' \le k$. Then $u_{\mu'}(x) - k(x - m) \ge 0$ tends to $k(m - m')$ at $+\infty$, and $u_{\mu'}(x) - k(m - x) \ge 0$ tends to $k(m' - m)$ at $-\infty$, so $m' = m$. For $x \ge m$ and every measure $\rho$ of mass $k$ and barycenter $m$, $u_\rho(x) - k(x - m) = 2\int (y - x)^+\,d\rho(y)$, and symmetrically for $x \le m$. Given $\varepsilon > 0$, choose $x_0 \ge m \ge x_0'$ with $2\int (y - x_0)^+\,d\mu' + 2\int (x_0' - y)^+\,d\mu' < \varepsilon$; pointwise convergence at $x_0$ and $x_0'$ gives $2\int (y - x_0)^+\,d\mu_n + 2\int (x_0' - y)^+\,d\mu_n < 2\varepsilon$ for $n$ large. Since $|y|\,1_{\{|y| > 2R\}} \le 2((y - R)^+ + (-R - y)^+)$ for $R \ge 0$, the measures $\mu_n$ with $n$ large put mass at most $2\varepsilon/R$ outside $[-2R, 2R]$ and have first moment at most $2\varepsilon$ there, for every $R \ge \max(x_0, -x_0', 0)$; each of the finitely many remaining $\mu_n$ has the same properties for $R$ large, so the family $(\mu_n)$ is tight and has uniformly integrable first moments. By Prokhorov's theorem every subsequence has a further subsequence converging weakly to some $\nu$ of mass $k$, with convergence of first moments by uniform integrability; by the first direction its potentials converge to $u_\nu$, so $u_\nu = u_{\mu'}$ and $\nu = \mu'$. Hence the whole sequence converges to $\mu'$ weakly with convergence of first moments.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.1, Proposition 4.2.
- C. Marinelli, "On certain representations of pricing functionals", *Annals of Finance* 20:91–127, 2024, <https://doi.org/10.1007/s10436-024-00438-5>, open access: Section 5, Proposition 5.1 and its proof, for a finite measure on $[0, \infty[$ with finite first moment and the restriction to $[0, \infty[$ of a convex function on an open set containing it, integrable for that measure (part 1, on each half-line).
- F. Hirsch and B. Roynette, "A new proof of Kellerer's theorem", *ESAIM: Probability and Statistics* 16:48–60, 2012, <https://doi.org/10.1051/ps/2011164>: Section 2.1, Proposition 2.1 (part 2, through the second derivatives) and Proposition 2.3 with its proof (part 3, for uniformly integrable families), for probability measures with finite first moment; measures of mass $k > 0$ by normalization.
