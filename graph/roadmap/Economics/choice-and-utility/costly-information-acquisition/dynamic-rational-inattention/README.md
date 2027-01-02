# Dynamic rational inattention

An agent who pays for information in every period at a cost proportional to the mutual information between her signals and the history of states behaves as a dynamic logit chooser whose payoffs include an endogenous term $\log q_t(a_t \mid a^{t-1}, y^{t-1})$: a predisposition toward actions she takes often at that point of the decision tree. At points that are reached with positive probability and have positive discount weight, the optimal predispositions equal her average behavior there.

## Idea

Rarely chosen actions can only become appealing after costly updating of beliefs, so they carry a virtual switching cost. This generates inertia and delay: the agent tends to repeat past actions and postpones decisions, and an econometrician fitting dynamic logit would estimate utilities net of this cost.

## Statements

- [Dynamic rational inattention is dynamic logit with an endogenous bias](dynamic-rational-inattention-is-biased-dynamic-logit.md)

## Sources

- J. Steiner, C. Stewart and F. Matějka, "Rational inattention dynamics: inertia and delay in decision-making", *Econometrica* 85(2) (2017), 521–553, <https://doi.org/10.3982/ECTA13636>.
