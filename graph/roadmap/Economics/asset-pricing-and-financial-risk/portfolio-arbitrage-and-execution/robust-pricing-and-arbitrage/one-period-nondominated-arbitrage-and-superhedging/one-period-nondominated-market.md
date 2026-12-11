# One-period nondominated market

Let $(\Omega, \mathcal F)$ be a measurable space with the filtration

$$\mathcal F_0 = \{\emptyset, \Omega\} \subseteq \mathcal F_1 = \mathcal F,$$

and let $\mathcal P$ be a nonempty convex set of [probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal F$. A set is *$\mathcal P$-polar* if it is contained in some $A \in \mathcal F$ with $P(A) = 0$ for all $P \in \mathcal P$, and a property holds *$\mathcal P$-quasi surely* (q.s.) if it holds outside a $\mathcal P$-polar set. The stock prices are a deterministic $S_0 \in \mathbb R^d$ and an $\mathcal F$-measurable $\mathbb R^d$-valued random vector $S_1$; write $\Delta S = S_1 - S_0$. The market satisfies $\mathrm{NA}(\mathcal P)$ if for $H \in \mathbb R^d$, $H \cdot \Delta S \ge 0$ $\mathcal P$-q.s. implies $H \cdot \Delta S = 0$ $\mathcal P$-q.s.

For a probability measure $R$ on $\mathcal F$, write $R \lll \mathcal P$ if $R \ll P$ for some $P \in \mathcal P$. Expectations of measurable $f : \Omega \to [-\infty, \infty]$ are $E_R[f] = E_R[f^+] - E_R[f^-]$ with $\infty - \infty = -\infty$. The set of martingale measures is $\mathcal Q = \{Q : Q \lll \mathcal P,\ E_Q[\Delta S] = 0\}$, and the superhedging price of a real random variable $f$ is

$$\pi(f) = \inf\{x \in \mathbb R : x + H \cdot \Delta S \ge f\ \mathcal P\text{-q.s. for some } H \in \mathbb R^d\}, \qquad \inf \emptyset = +\infty.$$

## Depends on

- [Probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 3, the one-period setting at the start of Section 3 (PDF pp. 12–13), with the notation of Section 1.1 (polar sets, quasi-sure, the convention (1.1)).
