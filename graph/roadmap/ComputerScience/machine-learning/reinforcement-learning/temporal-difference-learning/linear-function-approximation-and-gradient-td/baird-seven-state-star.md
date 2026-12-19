# Baird's seven-state star

The seven-state version of Baird's example is a Markov decision process with states
$1,\ldots,7$ and discount $\gamma=0.99$. Each episode starts uniformly over these
states. No transition terminates, so the process is continuing and discounted by
$\gamma$. All transitions have reward zero.
At every state the two available actions have the following laws:

- **Dashed:** choose the next state uniformly from $1,\ldots,6$.
- **Solid:** move to state $7$.

The behaviour policy $b$ chooses dashed with probability $6/7$ and solid with
probability $1/7$ at each state. Under $b$ the next state is uniform on all seven
states. The target policy $\pi$ always chooses solid.

Let $e_1,\ldots,e_8$ be the standard basis of $\mathbb R^8$. The feature columns are

$$
x(i)=2e_i+e_8\quad(1\le i\le 6),\qquad x(7)=e_7+2e_8.
$$

For weights $w\in\mathbb R^8$ the estimate at $s$ is $v_w(s)=x(s)^\top w$.
Write $X$ for the $7\times 8$ matrix with row $s$ equal to $x(s)^\top$.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Transition matrix of a stochastic policy](../../stochastic-policies-and-discounted-occupancy/policy-kernel.md)

## Proof depends on

None.

## Sources

- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), 2nd ed., MIT Press, 2018, authors’ 2020 PDF, §11.2, pp. 261–262, Figure 11.1 (states, transitions, policies and features); p. 285, historical note on §11.2 (attribution of the modified example).
- L. Baird, [*Residual Algorithms: Reinforcement Learning with Function Approximation*](http://www.leemon.com/papers/1995b.pdf), ICML 1995, author’s corrected copy dated 15 July 1995, §3, Figure 1 and PDF pp. 2–3 (the original six-state star).
