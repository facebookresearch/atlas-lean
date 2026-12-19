
# Equilibrium allocations maximize total output

In the [assignment economy with large firms](../../../not-yet-classified/large-firm-sorting/assignment-economy.md), let $(w, \mathcal R)$ be an equilibrium, and let

$$\pi(y) = \sup_{x \ge 0,\ \theta \ge 0} \bigl(f(x, y, \theta) - \theta\, w(x)\bigr)$$

be the maximal profit of a firm of type $y$. Assume that:

- for every $y$, the profits $f(x, y, \theta) - \theta\, w(x)$ with $x, \theta \ge 0$ are bounded above, so that $\pi(y)$ is finite;
- $\pi \ge 0$, $\pi$ is $H_f$-integrable and $w$ is $H_w$-integrable;
- firms with positive profit use their whole resource: the marginal of $\mathcal R$ on firm types equals $H_f$ on every Borel subset of $\{\pi > 0\}$;
- the workers hired equal $H_w$ on $\{w > 0\}$: $\int_{A \times [0, \infty)^2} \theta\, d\mathcal R = H_w(A)$ for every Borel set $A \subseteq \{w > 0\}$.

Then $f$ is $\mathcal R$-integrable, and $\mathcal R$ maximizes total output $S(\mathcal R') = \int f(x, y, \theta)\, d\mathcal R'$ over the feasible allocations $\mathcal R'$ under which $f$ is integrable: $S(\mathcal R') \le S(\mathcal R)$ for each of them.

## Sources
- J. Eeckhout and P. Kircher, "Assortative matching with large firms", *Econometrica* 86(1):85–132, 2018, <https://doi.org/10.3982/ECTA14450>; locators follow the authors' accepted manuscript in the University of Edinburgh repository, whose numbering may differ from the journal article: Section 3, the proof of Proposition 1, which invokes the first welfare theorem: with quasi-linear utility every equilibrium maximizes the sum of outputs. The conditions on profits, wages and the use of resources, and the argument, are derived here.
