# SARSA(λ) action values after an episode

Let $S$ be a set of states and $A$ a set of actions, and let the learning rate $\alpha$ and the trace decay $\lambda$ be real numbers. An *episode* is a finite list of steps $(s_1, a_1, r_1), \ldots, (s_n, a_n, r_n)$, each a visited state $s_i \in S$, an action $a_i \in A$ and a real reward $r_i$. The learner starts from real action values $Q(s, a)$ and real eligibility traces $e(s, a)$ on $S \times A$. At step $i = 1, \ldots, n$ it

1. increases the trace $e(s_i, a_i)$ of the visited pair by $1$;
2. forms the temporal-difference error $\delta_i = r_i + Q(s_{i+1}, a_{i+1}) - Q(s_i, a_i)$ with the current values, where $0$ takes the place of $Q(s_{i+1}, a_{i+1})$ at the last step;
3. replaces $Q(s, a)$ by $Q(s, a) + \alpha\,\delta_i\,e(s, a)$ for every pair $(s, a)$;
4. multiplies every trace by $\lambda$.

The *action values after the episode* are the values $Q$ at the end. For the empty episode they are the initial ones.

## Sources

- introduced here, for the model-free SARSA(λ) learner of W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which is stated there for the two stages of a trial of the two-step task, with traces set to $0$ at the beginning of each trial, and which attributes SARSA(λ) to G. A. Rummery and M. Niranjan (1994), its reference [52].
