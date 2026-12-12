# Hardness of learning halfspaces with noise

Guruswami and Raghavendra, and independently Feldman, Gopalan, Khot and Ponnuswami, proved that proper agnostic learning of halfspaces is NP-hard even when some halfspace is almost perfect and only accuracy slightly above one half is required.

**Theorem (Guruswami–Raghavendra, 2009).** For every constant $\varepsilon$ with $0 < \varepsilon < 1/4$, the following promise problem is $\mathrm{NP}$-hard: given a multiset of labeled examples $(x_j, y_j) \in \mathbb{Q}^n \times \{-1, 1\}$ (each $x_j$ given in binary), distinguish the case that some halfspace $x \mapsto \mathrm{sign}(\langle w, x \rangle - \theta)$, with the convention $\mathrm{sign}(0) = 1$, agrees with the labels on at least a $1 - \varepsilon$ fraction of the examples from the case that every halfspace agrees with them on at most a $1/2 + \varepsilon$ fraction. Equivalently, for systems of linear inequalities over $\mathbb{Q}$ in which every inequality has the form $\langle a, w \rangle \ge 0$ or $\langle a, w \rangle < 0$, it is $\mathrm{NP}$-hard to distinguish whether some $w$ satisfies a $1 - \varepsilon$ fraction of the inequalities or every $w$ satisfies at most a $1/2 + \varepsilon$ fraction.

## Expansion

The reduction is from Label Cover: each label-cover vertex corresponds to a block of coordinates, and examples are points of a carefully designed distribution supported on few blocks at a time, with labels determined by the constraints. Completeness: a satisfying labeling gives a halfspace whose weights are the indicator vectors of the chosen labels. Soundness rests on a decoding lemma: if a halfspace agrees with a $1/2 + \varepsilon$ fraction of the examples, then its weight vector restricted to some blocks is dominated by a few large coordinates (via a critical-index and regularity analysis together with a Berry–Esseen-type central limit argument for regular halfspaces), which can be decoded into a labeling satisfying a noticeable fraction of constraints.

Key unstated prerequisites needed before this node is ready for formalization:

- Label Cover with small soundness.
- The critical-index decomposition and Berry–Esseen-type estimates for regular linear forms.
- The decoding lemma from agreeing halfspaces to label-cover labelings.

## Depends on

- [Efficient PAC learning of representation classes](efficient-pac-learning-of-representation-classes.md)

## Proof depends on

- [Efficient PAC learning of representation classes](efficient-pac-learning-of-representation-classes.md)
- [Learners and agnostic PAC learnability](../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Sources

- V. Guruswami and P. Raghavendra, "Hardness of learning halfspaces with noise", SIAM Journal on Computing 39(2) (2009), 742–765, [doi:10.1137/070685798](https://doi.org/10.1137/070685798) (main hardness theorem for halfspaces and linear inequalities).
