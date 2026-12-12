# Dasgupta splitting index characterizes active label complexity

Dasgupta introduced the splitting index, a parameter of a hypothesis class and distribution that characterizes the label complexity of realizable active learning up to logarithmic factors.

**Theorem (Dasgupta, 2005).** Let $H$ have VC dimension $d < \infty$, let $D$ be a distribution on $X$, and let $d(h, h') = \Pr_D[h(x) \ne h'(x)]$. For a finite set $Q$ of unordered pairs of hypotheses and $x \in X$, let $Q_x^+$ and $Q_x^-$ be the pairs of $Q$ both of whose members label $x$ positively, respectively negatively; $x$ $\rho$-splits $Q$ if $\max(|Q_x^+|, |Q_x^-|) \le (1 - \rho)|Q|$. A set $S \subseteq H$ is $(\rho, \Delta, \tau)$-splittable if for every finite set $Q$ of pairs in $S$ at distance greater than $\Delta$, $\Pr_{x \sim D}[x \text{ } \rho\text{-splits } Q] \ge \tau$ (vacuous if $Q = \varnothing$). For a target $h^* \in H$, $B(h^*, r) = \{h \in H : d(h, h^*) \le r\}$.

1. (Upper bound) If for some $\rho, \tau \in (0, 1)$ the set $B(h^*, 4\Delta)$ is $(\rho, \Delta, \tau)$-splittable for every $\Delta \ge \varepsilon/2$, then there is an active learner that, for target $h^*$, with probability at least $3/4$ outputs a hypothesis of error at most $\varepsilon$ using $\tilde O\bigl(\frac1\varepsilon + \frac{d}{\rho\tau}\bigr)$ unlabeled examples and $\tilde O\bigl(\frac{d}{\rho}\bigr)$ label requests, where $\tilde O$ hides factors polylogarithmic in $1/\varepsilon$, $1/\rho$, $1/\tau$ and $d$.
2. (Lower bound) If for some $\Delta$ and $\tau < 1/2$ some ball $B(h_0, \Delta)$ (with a finite subset of pairs witnessing it) is not $(\rho, \Delta, \tau)$-splittable, then every active learner that, for every target in that ball, outputs with probability greater than $3/4$ a hypothesis within distance $\Delta/2$ of the target must use at least $1/\tau$ unlabeled examples or at least $1/\rho$ label requests (Theorem 2 of the source).

The cover-based learner of part 1 is not efficient in general.

## Expansion

Upper bound: start from an $\varepsilon/2$-cover of $H$ of size $(1/\varepsilon)^{O(d)}$, form the set $Q$ of all pairs at distance more than $\Delta$, and repeatedly draw unlabeled points until one $\rho$-splits the current $Q$ (expected $1/\tau$ draws by splittability), query its label, and discard inconsistent hypotheses; each query removes a $\rho$ fraction of the pairs, so $O(d\log(1/\varepsilon)/\rho)$ queries reduce $Q$ to empty at scale $\Delta$, and halving $\Delta$ down to $\varepsilon$ costs only logarithmic overhead. Lower bound: a finite set of pairs that is rarely split forces the learner either to draw many points to find a splitting one or to query many points that each eliminate few pairs; an adversary keeps a pair of far-apart hypotheses consistent, which by the triangle inequality forces error at least $\Delta/2$ for one of them.

Key unstated prerequisites needed before this node is ready for formalization:

- The splitting index and $(\rho, \Delta, \tau)$-splittability of balls in the disagreement pseudometric.
- Covers of $H$ of size $(1/\varepsilon)^{O(d)}$ and the pair-elimination argument.
- Adversary arguments for active learning lower bounds.

## Depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Proof depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Sources

- S. Dasgupta, "Coarse sample complexity bounds for active learning", Advances in Neural Information Processing Systems 18 (2005), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2005/hash/6e82873a32b95af115de1c414a1849cb-Abstract.html) (Theorem 2 for the lower bound and Theorem 4 for the upper bound).
