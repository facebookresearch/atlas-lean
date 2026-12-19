# Semi-gradient updates on Baird's seven-state star

Use the seven-state star with discount $\gamma=0.99$, features $x(s)$ and estimates
$v_w(s)=x(s)^\top w$. Fix a step size $\alpha>0$ and initial weights $w_0\in\mathbb R^8$.

**Sampled off-policy TD(0).** The sampled process is one continuing trajectory
$S_0,S_1,\ldots$ discounted by $\gamma$, with $S_0$ uniform on the seven states.
Sutton and Barto call the task episodic with this start law, but no transition of the
star terminates; under $b$ the start law is also the law of each next state. At time $t\ge 0$, take action $U_t$ from the behaviour
policy $b$ at state $S_t$ and observe the next state $S_{t+1}$. Using the target
policy $\pi$, set $\rho_t=\pi(U_t\mid S_t)/b(U_t\mid S_t)$. The temporal-difference
update for this zero-reward transition is

$$
w_{t+1}=w_t+\alpha\rho_t\bigl(\gamma v_{w_t}(S_{t+1})-v_{w_t}(S_t)\bigr)x(S_t).
$$

**Synchronous semi-gradient sweep.** Instead of sampling, use the target policy's
successor $7$ for every state and weight all seven states equally. In this recursion
$k\ge 0$ counts sweeps and every summand uses the same weights:

$$
w_{k+1}=w_k+\frac{\alpha}{7}\sum_{s=1}^7
\bigl(\gamma v_{w_k}(7)-v_{w_k}(s)\bigr)x(s).
$$

## Depends on

- [Baird's seven-state star](baird-seven-state-star.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Action probability of a stochastic policy](../../stochastic-policies-and-discounted-occupancy/prob.md)
- [Bellman operator of a policy](../../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)

## Proof depends on

None.

## Sources

- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), 2nd ed., MIT Press, 2018, authors’ 2020 PDF, §9.4, p. 205, (9.8) and the gradient below it (linear features); §11.1, p. 258, (11.1)–(11.3) (sampled step); §11.2, pp. 261–262, Figures 11.1–11.2 and (11.9) (the two procedures on the star).
