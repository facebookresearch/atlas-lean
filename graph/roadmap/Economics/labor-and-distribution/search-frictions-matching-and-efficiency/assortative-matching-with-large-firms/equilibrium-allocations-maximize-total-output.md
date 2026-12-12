
# Equilibrium allocations maximize total output

In the [assignment economy with large firms](assignment-economy-with-large-firms.md), let $(w, \mathcal R)$ be an equilibrium, and let

$$\pi(y) = \sup_{x \ge 0,\ \theta \ge 0} \bigl(f(x, y, \theta) - \theta\, w(x)\bigr)$$

be the maximal profit of a firm of type $y$. Assume that:

- $\pi$ is finite, nonnegative and $H_f$-integrable, and $w$ is $H_w$-integrable;
- firms with positive profit use their whole resource: the firm marginal of $\mathcal R$ equals $H_f$ on $\{\pi > 0\}$;
- the workers hired equal $H_w$ on $\{w > 0\}$: $\int_{A \times [0, \infty)^2} \theta\, d\mathcal R = H_w(A)$ for every Borel $A \subseteq \{w > 0\}$.

Then $\mathcal R$ maximizes total output $S(\mathcal R') = \int f(x, y, \theta)\, d\mathcal R'$ over all feasible allocations $\mathcal R'$ for which this integral is defined.

## Depends on

- [Assignment economy with large firms](assignment-economy-with-large-firms.md)

## Proof depends on

The proof is a direct computation with the definitions; it cites no outside theorem.

For any feasible $\mathcal R'$, the definition of $\pi$ gives $f(x, y, \theta) \le \pi(y) + \theta\, w(x)$ everywhere. The firm marginal of $\mathcal R'$ is at most $H_f$ and $\pi \ge 0$, so $\int \pi(y)\, d\mathcal R' \le \int \pi\, dH_f$. The workers hired under $\mathcal R'$ are at most $H_w$, and $w \ge 0$ by the definition of a wage schedule, so, approximating $w$ from below by nonnegative simple functions,

$$\int \theta\, w(x)\, d\mathcal R' \le \int w\, dH_w.$$

Hence $S(\mathcal R') \le \int \pi\, dH_f + \int w\, dH_w$.

For the equilibrium $\mathcal R$, every point of its support solves the firm's problem, so $f = \pi(y) + \theta\, w(x)$ $\mathcal R$-almost everywhere. The firm marginal of $\mathcal R$ equals $H_f$ on $\{\pi > 0\}$, so $\int \pi(y)\, d\mathcal R = \int \pi\, dH_f$. The workers hired under $\mathcal R$ equal $H_w$ on $\{w > 0\}$, so $\int \theta\, w(x)\, d\mathcal R = \int w\, dH_w$. So $S(\mathcal R)$ attains the upper bound.

## Sources
- J. Eeckhout and P. Kircher, "Assortative matching with large firms", *Econometrica* 86(1):85–132, 2018, <https://doi.org/10.3982/ECTA14450> (version read: the authors' accepted manuscript in the University of Edinburgh repository; its numbering may differ from the journal article): Section 3, the proof of Proposition 1, which invokes the first welfare theorem: with quasi-linear utility every equilibrium maximizes the sum of outputs. The hypotheses on profits, full use of resources and market clearing, under which the argument goes through, are stated on this page.
