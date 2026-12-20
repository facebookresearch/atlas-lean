# One step of Simplex-PI contracts the sum of value errors

Let a discounted Markov decision process have $n\ge 1$ states, finite nonempty action
sets $A_i$, real transition rewards, stochastic transitions and discount $0<\gamma<1$.
For a deterministic stationary policy $\pi$ with value $V^\pi$, write $V^*$ for the
optimal value and $E(\pi)=\sum_i(V^*(i)-V^\pi(i))$.

In each state the gain is the largest action value against $V^\pi$ over $A_i$ minus
$V^\pi(i)$. Stop if no gain is positive. Otherwise choose any one state of largest
gain and switch only there to any maximizing admissible action. For the resulting
policy $\pi'$,

$$
E(\pi')\le\left(1-\frac{1-\gamma}{n}\right)E(\pi).
$$

Results stated with one action set at every state apply through the reduction on [Switching rules for discounted policy iteration](discounted-policy-switches.md).

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../../value-iteration/mdp.md)
- [Stochastic Markov decision process](../../value-iteration/stochastic.md)
- [Q-value of an action](../../value-iteration/q-value.md)
- [Value of a policy](../../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../value-iteration/optimal-value.md)

## Proof depends on

- [The value difference is the value of the averaged advantage](../../../machine-learning/reinforcement-learning/performance-difference-lemma/stoch-value-sub-eq-mrp-value.md)
- [The Abel resolvent of a stochastic matrix is stochastic](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/smul-inv-one-sub-smul-mem-row-stochastic.md)
- [No deterministic policy beats the optimal value](../../value-iteration/policy-value-le-optimal-value.md)

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1 for the rule, §2, Lemma 3 and footnote 3 for the rate, Lemma 10 and §6, (1)–(2) for the proof. The arXiv listing names Mathematics of Operations Research (INFORMS, 2016) as the paper's venue (arXiv:1306.0386v4, listing read 20 December 2026).
