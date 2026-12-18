# Oblivious adversarial bandit model

The objects of a $k$-armed oblivious adversarial bandit on which its regret is defined: the policies, the history of
play on a reward table and the action law of a policy on a reward table.
It also holds two policies of Auer, Cesa-Bianchi, Freund and Schapire for this model, with their regret bounds:
Exp3.P, whose weak regret is small with high probability, and Exp4, which combines the advice of experts and competes
with the best of them.

- [Policy for an oblivious adversarial bandit](policy.md)
- [History of play on a reward table](history.md)
- [Action law of a policy on a reward table](action-law.md)
- [The Exp3.P algorithm](exp3-p.md)
- [High-probability weak regret of Exp3.P](exp3-p-high-probability-weak-regret.md)
- [The Exp4 algorithm](exp4.md)
- [Expected regret of Exp4 against the best expert](exp4-regret-against-the-best-expert.md)

## Exp3 with time-varying learning rates

With non-increasing learning rates, Exp3 needs no knowledge of the horizon and keeps a regret bound of order
$\sqrt{n k \ln k}$ at every horizon $n$.

- [Exp3 with time-varying learning rates](exp3-with-time-varying-learning-rates.md)
- [Regret of Exp3 with non-increasing learning rates](regret-of-exp3-with-non-increasing-learning-rates.md)
