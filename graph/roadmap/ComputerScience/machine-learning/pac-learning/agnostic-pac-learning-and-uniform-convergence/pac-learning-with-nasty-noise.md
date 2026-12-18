# PAC learning with nasty noise

Bshouty, Eiron and Kushilevitz introduced the nasty noise model, in which an adversary sees the whole sample and corrupts an eta fraction of it, proved that error below 2 eta is impossible, and showed that 2 eta plus epsilon is achievable for every class of finite VC dimension.

**Theorem (Bshouty–Eiron–Kushilevitz, 2002).** In the nasty noise model with rate $0 \le \eta < 1/2$, the learner requests a sample size $m$; $m$ examples $(x_i, c(x_i))$ are drawn i.i.d. from $D \times c$; an adversary that knows $c$, $D$, the learner and the whole sample chooses a number $k$ of examples distributed as $\mathrm{Bin}(m, \eta)$ and replaces any $k$ examples of its choice by arbitrary labeled examples; the learner receives the modified sample. Let $C$ be a concept class over $X$.

1. If $C$ contains two concepts that differ on some point and agree on another point (nontrivial class), then for every $\eta > 0$ and every learner, there are $c \in C$ and $D$ such that the learner's output has error at least $2\eta$ with probability at least $1/2$, for every sample size.
2. If $\mathrm{VC}(C) = d < \infty$, then for every $\varepsilon, \delta > 0$ there is a (not necessarily efficient) learner that, with $m = O\bigl(\frac{1}{\varepsilon^2}(d\log\frac1\varepsilon + \log\frac1\delta)\bigr)$ examples, outputs with probability at least $1 - \delta$ a hypothesis in $C$ with error at most $2\eta + \varepsilon$.

## Expansion

Lower bound: choose $D$ placing mass $2\eta$ on a point $v$ where two concepts $c_1, c_2$ differ and the rest on a point $u$ where they agree. Under either target, the adversary changes the labels of about half of the copies of $v$ (an $\eta$ fraction of the sample in expectation) to the other concept's label, so the corrupted samples have the same distribution under both targets, and any hypothesis errs on $v$, a $2\eta$ mass, for one of them. Upper bound: output any $h \in C$ minimizing the empirical disagreement with the corrupted sample. By uniform convergence over the symmetric differences $\{h \triangle c\}$, which have VC dimension $O(d)$, the empirical disagreement of the target is about $\eta$ and that of any $h$ with error above $2\eta + \varepsilon$ is more than $\eta$ after corruption, since corrupting $\eta m$ examples can reduce $h$'s disagreements by at most $\eta m$.

Key unstated prerequisites needed before this node is ready for formalization:

- The nasty noise model and its comparison with malicious noise.
- Uniform convergence over symmetric differences of concepts.
- The indistinguishability construction for the $2\eta$ lower bound.

## Depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Sources

- N. H. Bshouty, N. Eiron and E. Kushilevitz, "PAC learning with nasty noise", Theoretical Computer Science 288(2) (2002), 255–275, [doi:10.1016/S0304-3975(01)00403-0](https://doi.org/10.1016/S0304-3975%2801%2900403-0) (lower bound $2\eta$ and the information-theoretic upper bound for finite VC dimension).
