# Closedness of superhedgeable claims under quasi-sure convergence

Let $(\Omega, \mathcal F)$ be a measurable space with a filtration $(\mathcal F_t)_{t = 0, \dots, T}$, let $\mathcal P$ be a nonempty set of [probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal F$, and let $S_0, S_1, \dots, S_T$ be $\mathcal F$-measurable $\mathbb R^d$-valued random variables (not necessarily adapted). Let $\mathcal H$ be the set of $\mathbb R^d$-valued processes $H = (H_1, \dots, H_T)$ with $H_t$ $\mathcal F_{t-1}$-measurable, and write $H \bullet S_T = \sum_{t=1}^T H_t \cdot (S_t - S_{t-1})$. A set is $\mathcal P$-polar if it is contained in some $A \in \mathcal F$ with $P(A) = 0$ for all $P \in \mathcal P$, and a property holds $\mathcal P$-quasi surely (q.s.) if it holds outside a $\mathcal P$-polar set. Assume $\mathrm{NA}(\mathcal P)$: for $H \in \mathcal H$, $H \bullet S_T \ge 0$ $\mathcal P$-q.s. implies $H \bullet S_T = 0$ $\mathcal P$-q.s.

Let $C = \{H \bullet S_T : H \in \mathcal H\} - L^0_+$, where $L^0_+$ is the set of nonnegative real random variables. Then $C$ is closed under $\mathcal P$-quasi-sure convergence: if $W^n \in C$ for $n \ge 1$ and $W$ is a real random variable with $W^n \to W$ $\mathcal P$-q.s., then $W \in C$.

## Depends on

- [Probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Convergent random subsequences](../../utility-maximization/one-step-and-dynamic-programming-lemmas/convergent-random-subsequences.md)

## Proof route

The proof proceeds by induction over the number of periods and, within one period, over the number of rows of the strategy matrix that vanish identically. It uses a measurable random subsequence along which a sequence of $\mathcal F_0$-measurable vectors with finite lower limit of norms converges (Kabanov and Stricker, "A teachers' note on no-arbitrage criteria", Séminaire de Probabilités XXXV, 2001, Lemma 2).

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 2, Theorem 2.2 (setting at the start of Section 2), proved after Theorem 2.3 (PDF pp. 10–12).
