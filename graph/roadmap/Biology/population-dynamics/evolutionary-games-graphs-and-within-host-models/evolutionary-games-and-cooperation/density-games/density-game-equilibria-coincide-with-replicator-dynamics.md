# Equilibria and monomorphic stability of density games coincide with the replicator equation

Let $n \ge 1$ phenotypes have abundances $x_1, \dots, x_n$, total $x_T = \sum_{j} x_j$ and frequencies $y_j = x_j / x_T$. Fix growth rates $r_i > 0$ and a payoff matrix $A = (a_{ij})$ with all $a_{ij} > 0$. The **density game** is the [vector field](../field.md)

$$\dot x_i = r_i\, x_i \left(1 - \frac{x_T}{K_i}\right), \qquad K_i = \sum_{j=1}^{n} a_{ij}\, y_j, \qquad i = 1, \dots, n,$$

with the [carrying capacities](../carrying-capacity.md) $K_i$, where a quotient by $0$ is read as $0$; states carry the maximum norm. Compare it with the [replicator equation](../../../replicator-dynamics/is-rest-point.md) $\dot y_i = y_i (f_i - \bar f)$, $f_i = \sum_j a_{ij} y_j$, $\bar f = \sum_j y_j f_j$, on the simplex. A [forward solution](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/is-forward-solution.md) is a function $x$ of time whose derivative at every $t \ge 0$ is the density game at $x(t)$.

**Theorem.**

1. The frequency map $x \mapsto x / x_T$ is a bijection from the non-trivial equilibria of the density game ($x_j \ge 0$ for all $j$ and $x \ne 0$) onto the rest points of the replicator equation in the simplex. At every non-trivial equilibrium each strategy present ($x_i \ne 0$) has $K_i = x_T$. For any other growth rates $r_i' > 0$, a state $x$ is an equilibrium for $r'$ iff it is one for $r$.
2. If $a_{ii} > a_{ji}$ for every $j \ne i$, the monomorphic equilibrium $E_i = a_{ii} e_i$ ($e_i$ the $i$-th unit vector) is asymptotically stable in the following sense: it is an equilibrium; for some $\delta > 0$, every state within $\delta$ of $E_i$ is the initial state of a forward solution; for some $\delta > 0$, every forward solution starting in the nonnegative orthant within $\delta$ of $E_i$ stays in the nonnegative orthant; $E_i$ is [Lyapunov stable](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/is-lyapunov-stable.md); for some $\delta > 0$, every forward solution starting within $\delta$ of $E_i$ tends to $E_i$; and $E_i$ is [locally exponentially stable](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/is-locally-exponentially-stable.md).
3. The origin is an equilibrium and is not Lyapunov stable: there is $\varepsilon > 0$ such that for every $\delta > 0$ some forward solution that stays in the nonnegative orthant starts within $\delta$ of $0$ and reaches norm at least $\varepsilon$ at some time $t \ge 0$.

## Sources

- S. Novak, K. Chatterjee and M. A. Nowak, "Density games", *Journal of Theoretical Biology* (2013), Section 2, Eqs. (2)–(4) and Theorem 1, <https://doi.org/10.1016/j.jtbi.2013.05.029> (PMC3753514).
