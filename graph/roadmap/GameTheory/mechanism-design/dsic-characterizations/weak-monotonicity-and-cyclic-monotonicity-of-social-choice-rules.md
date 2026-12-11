# Weak monotonicity and cyclic monotonicity of social choice rules

Let $I$ be a set of agents and $A$ a set of alternatives, and let each agent $i$ have an arbitrary set $V_i$ of admissible valuations $v : A \to \mathbb{R}$; no convexity, finiteness or connectedness of $V_i$ is assumed. A social choice rule $f$ maps each profile $(v_j)_{j \in I}$ with $v_j \in V_j$ to an alternative, which an agent with valuation $v$ values at $v(f(\cdot))$. Fix an agent $i$ and reports $b_{-i}$ of the other agents, and write $f_i(w) = f(w, b_{-i})$ for each report $w \in V_i$ of agent $i$. The *gain* of the step from a report $w$ to a report $v$ is

$$\ell(w, v) = v(f_i(v)) - v(f_i(w)),$$

what an agent whose true valuation is $v$ gains, before payments, by reporting $v$ rather than $w$; each step is valued by the valuation at its end.

- $f$ is [weakly monotone](is-weakly-monotone.md) if for every agent $i$, all reports $b_{-i}$ of the others and all $v, v' \in V_i$, $\ell(v, v') + \ell(v', v) \ge 0$: with $a = f(v, b_{-i})$ and $a' = f(v', b_{-i})$, $v'(a') - v'(a) \ge v(a') - v(a)$.
- $f$ is [cyclically monotone](is-cyclically-monotone.md) if for every agent $i$, all reports $b_{-i}$ of the others, every $k \ge 0$ and all $v^0, v^1, \dots, v^k \in V_i$ with $v^k = v^0$ (repetitions allowed), $\sum_{j=0}^{k-1} \ell(v^j, v^{j+1}) = \sum_{j=0}^{k-1} \bigl(v^{j+1}(f_i(v^{j+1})) - v^{j+1}(f_i(v^j))\bigr) \ge 0$.

Closed sequences with $k \le 1$ have gain $0$, and the closed sequence $v, v', v$ ($k = 2$) shows that a cyclically monotone rule is weakly monotone. Both conditions compare reports of one agent with the others' reports fixed: the cycles run through agent $i$'s reports, not through alternatives.

The two-step implication has its own [statement](is-weakly-monotone-2.md).

## Sources

- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007, §9.5.2, Definition 9.28 (weak monotonicity).
- I. Ashlagi, M. Braverman, A. Hassidim and D. Monderer, "Monotonicity and implementability", *Econometrica* 78(5) (2010), 1749–1772, §2, p. 1752, conditions (2) and (3), for one agent; a deterministic outcome $a$ is the unit vector $e_a$, which $v$ values at $v(a)$.
