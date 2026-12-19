# Equivalence of models for polynomial PAC learnability

Polynomial PAC learnability does not depend on standard modeling choices: one versus two example oracles, fixed versus variable accuracy and confidence, and deterministic versus randomized hypotheses all give the same learnable classes.

Let $C = \bigcup_n C_n$ be a parametrized concept class over domains $X_n$ with representation size $s$, and $H = \bigcup_n H_n$ a hypothesis class that contains the constant hypotheses and is closed under the polynomial-time constructions used below (majority votes, conjunctions and disjunctions of polynomially many members). Consider polynomial PAC learnability of $C$ by $H$ in the variants: (a) one oracle of labeled examples from an arbitrary distribution; (b) two oracles of positive and negative examples with separate error requirements; (c) fixed accuracy and confidence, say $\varepsilon = \delta = 1/4$, with running time polynomial in $n$ and $s$; (d) randomized hypotheses.

**Theorem (Haussler-Kearns-Littlestone-Warmuth).** Under these closure assumptions, $C$ is polynomially learnable by $H$ in any one of the models (a)-(d) if and only if it is in every other. In particular, a learner achieving some fixed error below $1/2$ with some fixed success probability above $0$ can be converted into one achieving arbitrary $\varepsilon, \delta \in (0,1)$ in time polynomial in $1/\varepsilon$, $\log(1/\delta)$, $n$ and $s$.

## Expansion

Confidence amplification runs the learner $O(\log(1/\delta))$ times and selects a good output by testing on a fresh sample with Chernoff bounds. The one-versus-two-oracle equivalence simulates a two-button oracle by rejection sampling from a single oracle when both labels are not too rare, and handles rare labels by outputting a constant hypothesis; the converse filters a single distribution into its positive and negative parts. Accuracy amplification for fixed-accuracy learners requires a boosting-type construction or Occam-style arguments, depending on the closure assumptions. A good expansion adds pages for confidence amplification by testing and the oracle simulation lemmas.

## Depends on

- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)
- [Efficient PAC learning of representation classes](../../computational-complexity-of-learning/efficient-pac-learning-of-representation-classes.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- David Haussler, Michael Kearns, Nick Littlestone, Manfred K. Warmuth, *Equivalence of models for polynomial learnability*, Information and Computation 95(2) (1991), Section 3, main equivalence theorems for the model variants. <https://doi.org/10.1016/0890-5401(91)90042-z>
