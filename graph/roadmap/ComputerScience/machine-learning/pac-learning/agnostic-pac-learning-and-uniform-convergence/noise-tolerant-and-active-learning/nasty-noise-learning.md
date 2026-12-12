# Learning under nasty noise

When an adversary inspects the whole sample and replaces a binomially distributed fraction $\eta$ of it, accuracy below $2\eta$ is impossible, while classes of finite VC dimension are learnable to accuracy $\varepsilon > 2\eta$ from polynomially many examples.

In the nasty noise model with rate $\eta \in [0, 1/2)$, the learner requests $m$ examples; $m$ points are drawn i.i.d. from $D$ and labeled by the target $c^\star \in C$, a number $K \sim \operatorname{Bin}(m, \eta)$ is drawn, and an adversary that sees the sample, $D$, $c^\star$ and the learner replaces $K$ examples of its choice by arbitrary labeled examples. A learner achieves accuracy $\varepsilon$ with confidence $1 - \delta$ if for every $c^\star \in C$ and $D$ its output $h$ satisfies $D(h \ne c^\star) \le \varepsilon$ with probability at least $1 - \delta$.

**Theorem (Bshouty-Eiron-Kushilevitz).** (i) For every nontrivial class $C$ (containing two concepts that disagree at some point and agree at another) and every $\varepsilon < 2\eta$, no algorithm achieves accuracy $\varepsilon$ with confidence $1 - \delta$ for all targets and distributions, for confidence parameters $\delta$ below an absolute constant (as specified in the source), whatever the sample size. (ii) If $C$ has VC dimension $d < \infty$ and $\varepsilon > 2\eta$, then for every $\delta \in (0,1)$ there is a learner achieving accuracy $\varepsilon$ with confidence $1 - \delta$ from a number of examples polynomial in $d$, $1/(\varepsilon - 2\eta)$ and $\log(1/\delta)$; this learner need not be computationally efficient.

## Expansion

For (i), place mass $2\eta$ on a point where two concepts disagree; in each of the two worlds the adversary relabels about half of the examples at that point, so that both worlds produce nearly the same sample law and any output errs on that point in one of them with probability close to $1/2$. For (ii), output a hypothesis of $C$ minimizing disagreements: the adversary changes about $\eta m$ labels, each of which can move the comparison between a candidate and the target by at most one, and uniform convergence over the VC class controls the clean empirical errors. A good expansion adds pages for the nasty noise model, the two-world construction and the disagreement-minimization analysis.

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)
- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Uniform convergence implies ERM is an agnostic PAC learner](../uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md)

## Sources

- Nader H. Bshouty, Nadav Eiron, Eyal Kushilevitz, *PAC learning with nasty noise*, Theoretical Computer Science 288(2) (2002), Sections 3-4 (the impossibility of accuracy below 2 eta and the polynomial sample bound for finite VC dimension). <https://doi.org/10.1016/s0304-3975(01)00403-0>
