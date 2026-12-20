# Tree and grass biomass under random fires: the piecewise-deterministic model and its grass-free states

**Model.** Let $w(t), g(t) \in [0,1]$ be tree and grass biomass relative to their carrying capacities. Between fires they follow, with growth rates $r_w, r_g > 0$, the competition system

$$ w' = r_w w (1 - w), \qquad g' = r_g g (1 - g - w). $$

Fires occur at random times $t_{n+1} = t_n + \tau_{n+1}$ with state-dependent intensity: $\Pr(\tau_{n+1} > t \mid (w,g)(t_n)) = \exp\bigl( -\int_0^t \lambda(\pi_s(w(t_n), g(t_n)))\, ds \bigr)$, where $\pi_s$ is the flow of the system above and $\lambda : [0,1]^2 \to [0,\infty)$ is bounded and continuous with $\lambda(w, 0) = 0$ and $\lambda(w,g) > 0$ for $g > 0$ (fire needs grass fuel). At a fire, biomass drops by fixed fractions, $(w,g) \mapsto S(w,g) = ((1 - M_w) w, (1 - M_g) g)$ with $M_w, M_g \in (0,1)$. The density $p(t,w,g)$ of the state is governed by the Fokker–Planck equation

$$ \partial_t p + \partial_w\bigl( r_w w(1-w) p \bigr) + \partial_g\bigl( r_g g (1 - g - w) p \bigr) = -\lambda(w,g) p + \frac{\lambda(S^{-1}(w,g))\, p(t, S^{-1}(w,g))}{(1 - M_w)(1 - M_g)}. $$

**Proposition.**

1. (The source's Section 2 and the proof of its Theorem 1.) The process $\xi(t) = (w(t), g(t))$ is a piecewise-deterministic Markov process with state space $[0,1]^2$. It induces a stochastic semigroup $\{P(t)\}_{t \ge 0}$ on $L^1((0,1]^2)$ with two-dimensional Lebesgue measure, and for an initial probability density $f$, $p(t,\cdot) = P(t)f$ solves the equation above in the weak (integral) sense: for every $C^1$ function $\varphi$ with compact support that vanishes outside $(0,1)^2$, $\int \varphi\, p(t) - \int \varphi f = \int_0^t \int \bigl(\langle b, \nabla \varphi \rangle + \lambda (\varphi \circ S - \varphi)\bigr)\, p(s)\, ds$, where $b(w,g) = (r_w w(1-w), r_g g(1-g-w))$ is the competition field.
2. (The source's Remark 1.) If $g(0) = 0$, then $g(t) = 0$ for all $t \ge 0$ and no fire ever occurs; if in addition $w(0) > 0$, then $w(t) \to 1$ as $t \to \infty$. Consequently the point masses $\delta_{(1,0)}$ and $\delta_{(0,0)}$ are invariant measures of $\xi$. If $w(0) = 0$ and $g(0) > 0$, then $w(t) = 0$ and $g(t) > 0$ for all $t \ge 0$.

## Expansion

The process is a piecewise-deterministic Markov process: deterministic flow between jumps, jumps at state-dependent rate $\lambda$, and the deterministic jump map $S$. Its densities evolve by a stochastic (positive, mass-preserving) semigroup $\{P(t)\}$ on $L^1$. The flow and $S$ each preserve the sets $\{g = 0\}$ and $\{w = 0\}$, and $\lambda(w,0) = 0$ means that no fire starts without grass fuel, so the grass-free segment is invariant and on it the logistic flow carries $w$ to $1$.

## Sources

- Paweł Klimasara, Marta Tyran-Kamińska, "A model for random fire induced tree-grass coexistence in savannas", Mathematica Applicanda 46 (2018), <https://doi.org/10.14708/ma.v46i1.6382>. Published version of arXiv:1806.03533, cited next; locators there refer to the arXiv version.
- Paweł Klimasara, Marta Tyran-Kamińska, "A model for random fire induced tree-grass coexistence in savannas", arXiv (2018). Section 2 (model, equation (7), Theorem 1 and Remark 1) and Section 3 (the stochastic semigroup, conditions (K), (WI), (WT) and the proof of Theorem 1). <https://doi.org/10.48550/arXiv.1806.03533>
