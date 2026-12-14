# Equilibrium allocations maximize total output

In the assignment economy with large
firms, let $(w, \mathcal R)$ be an equilibrium, and let
$\pi(y) = \sup_{x, \theta \ge 0} \bigl(f(x, y, \theta) - \theta\, w(x)\bigr)$ be the maximal
profit of a firm of type $y$. Assume that:

* for every $y$, the profits $f(x, y, \theta) - \theta\, w(x)$ with $x, \theta \ge 0$ are bounded
  above, that is, $\pi(y)$ is finite;
* $\pi \ge 0$, $\pi$ is $H_f$-integrable and $w$ is $H_w$-integrable;
* the marginal of $\mathcal R$ on firm types equals $H_f$ on every Borel subset of $\{\pi > 0\}$;
* $\int_{A \times [0, \infty)^2} \theta\, d\mathcal R = H_w(A)$ for every Borel set
  $A \subseteq \{w > 0\}$.

Then $f$ is $\mathcal R$-integrable, and every feasible allocation $\mathcal R'$ such that $f$ is
$\mathcal R'$-integrable has total output $\int f\, d\mathcal R' \le \int f\, d\mathcal R$.

## Sources

- J. Eeckhout and P. Kircher, *Assortative matching with large firms*, Econometrica 86 (2018), p. 118, the proof of Proposition 1, Part I, with aggregate output (49), and p. 94, where the authors appeal to the first welfare theorem, payoffs being linear in money, for an equilibrium allocation giving at least the aggregate output of every feasible allocation. The conditions on profits, wages and the use of resources, and the argument, are derived here.
