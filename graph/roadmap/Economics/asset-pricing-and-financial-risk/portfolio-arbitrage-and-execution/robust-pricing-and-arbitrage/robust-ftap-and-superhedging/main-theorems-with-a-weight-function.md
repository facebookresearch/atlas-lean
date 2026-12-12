# Fundamental theorems and superhedging duality with a weight function

In a [nondominated discrete-time market](nondominated-discrete-time-market.md) with model set $\mathcal P$, options $g = (g^1, \dots, g^e)$ and consistent martingale measures $\mathcal Q$, let $\varphi \ge 1$ be a random variable with $|g^i| \le \varphi$ for $i = 1, \dots, e$, and let $\mathcal Q_\varphi = \{Q \in \mathcal Q : E_Q[\varphi] < \infty\}$.

1. $\mathrm{NA}(\mathcal P)$ holds if and only if for every $P \in \mathcal P$ there is $Q \in \mathcal Q_\varphi$ with $P \ll Q$.
2. Let $\mathrm{NA}(\mathcal P)$ hold and let $f : \Omega \to \mathbb R$ be [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md) with $|f| \le \varphi$. Then the superhedging price

    $$\pi(f) := \inf\{x \in \mathbb R : x + H \bullet S_T + h g \ge f\ \mathcal P\text{-q.s. for some semistatic } (H, h)\}, \qquad \inf \emptyset = +\infty,$$

    satisfies $\pi(f) = \sup_{Q \in \mathcal Q_\varphi} E_Q[f] \in (-\infty, \infty]$, and there is a semistatic $(H, h)$ with $\pi(f) + H \bullet S_T + h g \ge f$ $\mathcal P$-q.s.

3. Let $\mathrm{NA}(\mathcal P)$ hold and let $f : \Omega \to \mathbb R$ be upper semianalytic with $|f| \le \varphi$. The following are equivalent: $f$ is replicable, that is, $x + H \bullet S_T + h g = f$ $\mathcal P$-q.s. for some $x \in \mathbb R$ and semistatic $(H, h)$; the map $Q \mapsto E_Q[f] \in \mathbb R$ is constant on $\mathcal Q_\varphi$; for every $P \in \mathcal P$ there is $Q \in \mathcal Q_\varphi$ with $P \ll Q$ and $E_Q[f] = \pi(f)$.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](nondominated-discrete-time-market.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Fundamental theorem without options](../multi-period-arbitrage-and-superhedging-without-options/multi-period-fundamental-theorem-without-options.md)
- [Superhedging duality without options](../multi-period-arbitrage-and-superhedging-without-options/multi-period-superhedging-duality-without-options.md)
- [Martingale measures with an integrable weight](../multi-period-arbitrage-and-superhedging-without-options/martingale-measures-with-an-integrable-weight.md)
- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Superhedging bounds expectations under local martingale measures](../one-period-nondominated-arbitrage-and-superhedging/superhedging-bound-under-local-martingale-measures.md)
- [Existence of optimal superhedging strategies](../one-period-nondominated-arbitrage-and-superhedging/existence-of-optimal-superhedging-strategies.md)
- [Closedness of superhedgeable claims under quasi-sure convergence](../one-period-nondominated-arbitrage-and-superhedging/closedness-of-superhedgeable-claims.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Expansion

The proof establishes the three parts together by induction on the number of options, adding one option at a time. In the step for part 2 it separates a point strictly from a convex subset of $\mathbb R^2$. A good expansion links a page for strict separation of a point from a convex set in Euclidean space.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 5, Theorem 5.1 and its proof (PDF pp. 30–33), with Remark 5.2 (PDF p. 33).
