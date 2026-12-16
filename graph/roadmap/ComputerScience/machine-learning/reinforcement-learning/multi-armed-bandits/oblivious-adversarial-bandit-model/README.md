# Oblivious adversarial bandit model

The objects of a $k$-armed oblivious adversarial bandit on which its regret is defined: the policies, the history of
play on a reward table and the action law of a policy on a reward table.

- [Policy for an oblivious adversarial bandit](policy.md)
- [History of play on a reward table](history.md)
- [Action law of a policy on a reward table](action-law.md)

## Exp3 with time-varying learning rates

With learning rates that decrease over the rounds, Exp3 needs no knowledge of the horizon and keeps a regret bound of
order $\sqrt{n k \ln k}$ at every horizon $n$.

- [Exp3 with time-varying learning rates](exp3-with-time-varying-learning-rates.md)
- [Regret of Exp3 with non-increasing learning rates](regret-of-exp3-with-non-increasing-learning-rates.md)
