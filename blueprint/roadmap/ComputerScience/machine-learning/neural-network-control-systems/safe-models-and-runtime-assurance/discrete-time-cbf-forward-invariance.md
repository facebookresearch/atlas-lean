# Forward invariance under discrete-time control barrier functions

Any discrete-time controller selecting inputs in the DT-CBF admissible set $K_{\mathrm{cbf}}(x)$ renders the safe set $\mathcal{C} = \{x : h(x) \ge 0\}$ forward invariant and guarantees $h(x_k) \ge (1 - \gamma)^k h(x_0) \ge 0$ for all $k \ge 0$.

Let $x_{k+1} = f(x_k, u_k)$ be a discrete-time dynamical system on $X \times U$, let $h : X \to \mathbb{R}$ be a discrete-time control barrier function with safe set $\mathcal{C} = \{x \in X : h(x) \ge 0\}$ and decay constant $\gamma \in (0, 1]$, and let $\pi : X \to U$ be any feedback policy satisfying $\pi(x) \in K_{\mathrm{cbf}}(x)$ for every $x \in \mathcal{C}$.

Then for every initial state $x_0 \in \mathcal{C}$, the closed-loop trajectory $x_{k+1} = f(x_k, \pi(x_k))$ satisfies

$$
h(x_k) \ge (1 - \gamma)^k h(x_0) \ge 0 \qquad \text{for all } k \in \mathbb{N},
$$

with the convention $0^0 = 1$ when $\gamma = 1$ and $k = 0$. In particular, $x_k \in \mathcal{C}$ for every $k \in \mathbb{N}$, so $\mathcal{C}$ is forward invariant under $\pi$.

**Proof.** By induction on $k \ge 0$. At $k = 0$, $h(x_0) = (1 - \gamma)^0 h(x_0) \ge 0$ since $x_0 \in \mathcal{C}$. If $h(x_k) \ge (1 - \gamma)^k h(x_0) \ge 0$, then $x_k \in \mathcal{C}$, so $\pi(x_k) \in K_{\mathrm{cbf}}(x_k)$ and $1 - \gamma \ge 0$ yield $h(x_{k+1}) = h(f(x_k, \pi(x_k))) \ge (1 - \gamma) h(x_k) \ge (1 - \gamma)^{k+1} h(x_0) \ge 0$.

## Depends on

- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [Reachable sets, forward invariants and safety for discrete dynamics](../../../../Analysis/control-theory/discrete-time-systems-and-safety/reachable-sets-forward-invariants-and-safety-for-discrete-dy.md)

## Proof depends on

- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [Reachable sets, forward invariants and safety for discrete dynamics](../../../../Analysis/control-theory/discrete-time-systems-and-safety/reachable-sets-forward-invariants-and-safety-for-discrete-dy.md)

## Sources

- A. Agrawal and K. Sreenath, *Discrete control barrier functions for safety-critical control of discrete systems with application to bipedal robot navigation*, Robotics: Science and Systems XIII (RSS 2017), Proposition 4. <https://doi.org/10.15607/RSS.2017.XIII.073>
