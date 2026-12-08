# Self-defeating misguided learning

An agent who overestimates his own ability learns about an external fundamental from noisy output. Because output falls short of what he expects, he attributes the shortfall to the fundamental and changes his action accordingly; when the optimal action depends on ability and the fundamental in opposite directions, his adjustments make output fall further, so learning is self-defeating. His beliefs nevertheless converge almost surely to the unique belief at which he is no longer surprised on average.

## Idea

The limit belief is a Berk–Nash equilibrium of a single-agent problem: the fundamental at which average output under the induced action matches what the overconfident agent expects. Convergence is proved by bounding the beliefs the agent eventually rules out, then using those bounds to restrict his actions, in a contraction argument.

## Statements

- [Learning by an overconfident agent converges to the stable belief](overconfident-learning-converges-to-stable-belief.md)

## Sources

- P. Heidhues, B. Kőszegi and P. Strack, "Unrealistic expectations and misguided learning", *Econometrica* 86(4) (2018), 1159–1214, <https://doi.org/10.3982/ECTA14084>.
