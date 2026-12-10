# Admissible causal trace

Let $X$ and $A$ be sets of states and actions, not necessarily
finite or nonempty, let $\pi$ (the target) and $\mu$ (the behaviour) be stochastic policies, which
assign to each state $x$ a finitely supported probability distribution $\pi(\cdot \mid x)$,
$\mu(\cdot \mid x)$ on $A$, and let $c$ be a causal trace. The trace is *admissible* for
$(\pi, \mu)$ when

$$\mu(b \mid x_s)\, c_s(b, h_s) \le \pi(b \mid x_s)$$

for every $s \ge 1$, every history $h_s$ of length $s$ with last state $x_s$, and every action
$b \in A$.

In Lean it is `c.IsAdmissible π μ`, for `π μ : StochasticPolicy X A` with probabilities
`π.prob x b`. For the ratio formulation, see `isAdmissible_iff`.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 3.1 (p. 4), whose first result holds "under the assumption that $0 \le c_s \le \frac{\pi(a_s|x_s)}{\mu(a_s|x_s)}$". The product form above needs no division by $\mu(b \mid x_s)$.
