# Model-free fundamental theorem of asset pricing with a superlinear option

In the setting of [model-independent arbitrage with traded options](model-independent-arbitrage-with-traded-options.md), let the payoffs $\varphi_i$, $i \in I$, be continuous, let $g : \mathbb R_+ \to \mathbb R$ be convex with $g(y)/y \to \infty$ as $y \to \infty$, and suppose $0 \in I$ with $\varphi_0(x) = g(x_T)$. Put $m(x) = \sum_{t=1}^T g(x_t)$ and assume that for every $i \in I$, as $\|x\| \to \infty$, $\varphi_i^+(x)/m(x)$ has a finite limit and $\varphi_i^-(x)/m(x) \to 0$. Then the following are equivalent:

1. there is no model-independent arbitrage;
2. there is no model-independent arbitrage with a $g$-admissible trading strategy;
3. $\mathcal M_{(\varphi_i)} \ne \emptyset$.

## Depends on

- [Model-independent arbitrage with traded options](model-independent-arbitrage-with-traded-options.md)

## Proof depends on

- [Admissible measures for finitely many options with a superlinear weight](hahn-banach-step-for-weighted-option-portfolios.md)
- [Martingale measures tested by bounded continuous strategies](martingale-measures-tested-by-bounded-continuous-strategies.md)
- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Proof route

Statement 1 implies 2 because $\mathcal H_g \subseteq \mathcal H$. For 3 implies 1, under a martingale measure the gains of any trading strategy form a martingale transform, which is a true martingale once its terminal negative part is integrable; integrating a strictly positive arbitrage payoff then contradicts admissibility. For 2 implies 3, the calendar spreads $g(x_t) + g'(x_t)(x_{t+1} - x_t) \le g(x_{t+1})$ give a portfolio $\varphi_{-1} = Tg(x_T) - \sum_{t < T} g'(x_t)(x_T - x_t) \ge m$ built from $\varphi_0$ and $g$-admissible strategies. For every finite set of options and of bounded continuous one-step gains, the finite Hahn–Banach statement then gives an admissible measure that also satisfies $\int m\,d\pi \le 0$. These sets of measures are tight because $m$ grows superlinearly, so they are relatively compact by Prokhorov's theorem, and they are closed under weak convergence by the growth conditions. By the finite intersection property they have a common element, and that element is a martingale measure by the characterization through bounded continuous strategies.

## Sources

- B. Acciaio, M. Beiglböck, F. Penkner and W. Schachermayer, "A model-free version of the fundamental theorem of asset pricing and the super-replication theorem", *Mathematical Finance* 26(2):233–251, 2016, <https://doi.org/10.1111/mafi.12060>, read from the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file RFTAP_CORR_18_03.pdf): Section 1, Theorem 1.3; Section 2, Remark 2.1, the proof of Theorem 1.3 (both implications) and condition (i)*.
