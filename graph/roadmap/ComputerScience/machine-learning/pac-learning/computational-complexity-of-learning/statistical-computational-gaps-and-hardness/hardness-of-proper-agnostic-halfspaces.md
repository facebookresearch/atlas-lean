# NP-hardness of proper agnostic learning of halfspaces

Given labeled examples of which a $1 - \epsilon$ fraction is consistent with some halfspace, finding a halfspace agreeing with more than a $1/2 + \epsilon$ fraction is NP-hard, so proper agnostic learning of halfspaces is NP-hard.

A sample $\{(x_i, y_i)\}_{i \le N}$ with $x_i \in \mathbb{Q}^n$ and $y_i \in \{\pm1\}$ has agreement $\operatorname{agr}(h) = \frac1N|\{i : h(x_i) = y_i\}|$ with a halfspace $h(x) = \operatorname{sign}(\langle w, x\rangle - b)$.

**Theorem (Guruswami-Raghavendra).** For all constants $\varepsilon, \delta \in (0, 1/4)$, given a sample for which some halfspace has agreement at least $1 - \varepsilon$, it is NP-hard to find a halfspace with agreement at least $\frac12 + \delta$. Equivalently, the decision problem of distinguishing samples with $\max_h\operatorname{agr}(h) \ge 1 - \varepsilon$ from samples with $\max_h\operatorname{agr}(h) \le \frac12 + \delta$ is NP-hard. Hence proper agnostic learning of halfspaces to any constant accuracy better than random guessing is NP-hard.

## Expansion

The reduction is from a label cover or unique games-free gap problem through a dictatorship test for halfspaces: a long-code style encoding produces examples on which halfspaces close to dictators have high agreement, while any halfspace with agreement noticeably above $1/2$ must have a few influential coordinates, analyzed through the Berry-Esseen theorem and invariance principles for regular halfspaces; decoding influential coordinates gives a labeling of the underlying instance. A good expansion adds pages for the halfspace dictatorship test and the critical-index regularity lemma.

## Depends on

- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)
- [Learners and agnostic PAC learnability](../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Efficient PAC learning of representation classes](../efficient-pac-learning-of-representation-classes.md)
- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)

## Sources

- Venkatesan Guruswami, Prasad Raghavendra, *Hardness of learning halfspaces with noise*, SIAM Journal on Computing 39(2) (2009), Theorem 1.1 and Sections 3-5 (NP-hardness of learning halfspaces with noise). <https://doi.org/10.1137/070685798>
