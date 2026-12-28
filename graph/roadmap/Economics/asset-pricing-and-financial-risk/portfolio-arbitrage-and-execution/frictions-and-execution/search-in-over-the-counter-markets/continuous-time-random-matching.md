# A continuum of agents with deterministic type masses and meeting flows

For every choice of [finite-type matching data](finite-type-matching-rates.md) $(p^0,\eta,\theta,\nu)$ there exist an atomless probability space of agents $(I,\mathcal I,\lambda)$, a probability space of outcomes $(\Omega,\mathcal F,P)$ and a [Fubini extension](../../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-fubini-extension.md) $(I\times\Omega,\mathcal W,Q)$ of their product supporting the following system. Write $S$ for the type set and $R$ for the rate matrix determined by the data.

The type $\alpha(i,\omega,t)\in S$ and partner $\phi(i,\omega,t)\in I$ are defined for each agent $i$, outcome $\omega$ and time $t\ge 0$. For each agent, almost surely both paths are right continuous with left limits: at every time they are constant on a short interval starting there and, at positive times, on a possibly different interval immediately to the left.

- The type map is measurable for $\mathcal W\otimes\mathcal B([0,\infty))$, where $\mathcal B$ denotes the Borel sets. For each $t$, the partner map is $\mathcal W$-measurable into $(I,\mathcal I)$. For each outcome it is an involution on agents, and for almost every outcome it preserves $\lambda$. A distinct partner records a meeting after which neither agent has met anyone else.
- The type processes of any two distinct agents are independent. Write $p_k(t,\omega)=\lambda\{i:\alpha(i,\omega,t)=k\}$ and $x(t)=E_P[p(t,\cdot)]$. On a single event of probability one, $p(t,\omega)=x(t)$ for every $t\ge 0$, and $x$ solves the population equation with $x(0)=p^0$.
- Each agent's type is a continuous-time Markov chain with time-$t$ rate matrix $R(x(t))$. Thus the current type suffices for the conditional law of future types given past and present types. For $k\ne r$, if $C_{ikr}(t)$ counts that agent's jumps from $k$ to $r$ by $t$, then

    $$C_{ikr}(t)-\int_0^t \mathbf 1_{\{\alpha(i,\omega,u)=k\}} R_{kr}(x(u))\,du$$

    is a martingale: its values are integrable and its conditional expectation at a later time given the type history through an earlier time is its value at the earlier time.

For $k,l\in S$, let $N_{ikl}(t)$ count changes of $i$'s partner to a new partner other than $i$ by time $t$ at which the pre-meeting types of $i$ and the new partner are $k,l$, respectively. Set $\Theta_{kl}(t)=\int_I N_{ikl}(t)\,d\lambda(i)$. Almost surely, simultaneously for all $k,l$ and $t\ge 0$,

$$\Theta_{kl}(t)=E_P[\Theta_{kl}(t)]<\infty,\qquad \frac{d}{dt}\Theta_{kl}(t)=x_k(t)\theta_{kl}(x(t)).$$

## Depends on

- [Meeting rates and the population equation for finitely many types](finite-type-matching-rates.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Fubini extension](../../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-fubini-extension.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) (growth of meeting counts at interior dates)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) (the filtration of an agent's type history)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Exact law of large numbers](../../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/ae-integral-mul-eq.md) (bounded indicators at fixed times)

## Expansion

Construct the type and partner processes on the same extension, including the finite-population estimates and the passage to continuous time. Establish the individual transition rates, pairwise independence and the population equation. The fixed-time law for bounded indicators alone does not supply an event valid for every time or handle unbounded meeting counts. Establish the process version of the exact law, integrability and aggregation of the counts, and the formula for their growth rate.

## Sources

- D. Duffie, L. Qiao and Y. Sun, [“Continuous Time Random Matching”](https://www.darrellduffie.com/uploads/1/4/8/0/148007615/aap-2025_dqs.pdf), *The Annals of Applied Probability* 35(3):1755–1790, 2025, §2, pp. 1757–1760, footnotes 9, 11–12 and 15, the processes and counts preceding (1), (1)–(2), Definition 1 and Theorem 1(1) and (3); §1, pp. 1756–1757 and §§5.5–5.6, pp. 1782–1783 for the construction outline and uses of the exact law.
