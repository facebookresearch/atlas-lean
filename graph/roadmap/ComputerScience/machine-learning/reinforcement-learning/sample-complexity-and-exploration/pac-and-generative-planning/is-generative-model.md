# Is Generative Model

A generative oracle for a finite state space with measurable singletons satisfies two
conditions: every fixed response `oracle t s a` is measurable, and, for every finite adaptive
query strategy, each exact transcript has probability equal to the product of the queried
transition probabilities. These conditions specify fresh next-state samples with the queried
transition law. The natural-number argument counts calls; `q t` chooses the next state-action
pair from the preceding `t.val` outputs.

## Sources

- Kakade, *On the Sample Complexity of Reinforcement Learning* (2003), Section 2.4 and Definition 2.4.1, specialized to next-state outputs with known deterministic rewards. Kakade's device also returns a reward.
