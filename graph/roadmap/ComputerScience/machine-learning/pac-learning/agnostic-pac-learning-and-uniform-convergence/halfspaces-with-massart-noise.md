# Distribution-independent learning of halfspaces with Massart noise

Diakonikolas, Gouleakis and Tzamos gave the first polynomial-time algorithm that learns halfspaces under Massart noise with arbitrary marginals to misclassification error eta plus epsilon, where eta bounds the noise rate.

**Theorem (Diakonikolas–Gouleakis–Tzamos, 2019).** Let $f(x) = \mathrm{sign}(\langle w^*, x \rangle - \theta^*)$ be a halfspace on $\mathbb{R}^d$ and $0 \le \eta < 1/2$. A distribution $\mathcal{D}$ on $\mathbb{R}^d \times \{-1, 1\}$ satisfies the $\eta$-Massart noise condition with respect to $f$ if, for $x$ drawn from its marginal $\mathcal{D}_X$ (arbitrary), the label is $f(x)$ with probability $1 - \eta(x)$ and $-f(x)$ with probability $\eta(x)$, for an unknown function $\eta(x) \le \eta$. There is an algorithm that, given $\eta$, $0 < \varepsilon, \delta < 1$ and i.i.d. samples from such a $\mathcal{D}$ whose points are rational vectors of bit complexity at most $b$, outputs with probability at least $1 - \delta$ a hypothesis $h$, computable in polynomial time (a decision list of halfspaces), with misclassification error $\Pr_{\mathcal{D}}[h(x) \ne y] \le \eta + \varepsilon$, using time $\mathrm{poly}(d, b, 1/\varepsilon, \log(1/\delta))$.

## Expansion

The algorithm iteratively finds a halfspace that is accurate on a constant-probability region. On the current region it minimizes a convex surrogate, the LeakyReLU loss $\mathrm{LeakyReLU}_\eta(-y\langle w, x\rangle)$ with leakage parameter $\eta$, whose minimizer has misclassification error at most $\eta + \varepsilon$ on the subset of points where $|\langle w, x \rangle|$ is not too small. It assigns that halfspace's prediction to those points, removes them, and recurses on the remaining points; Massart noise is preserved under conditioning on regions defined by $x$. After polynomially many rounds the remaining mass is below $\varepsilon$, and the resulting decision list has error at most $\eta + \varepsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Massart (bounded) noise model and its preservation under conditioning on $x$.
- The LeakyReLU convex surrogate and its guarantee on large-margin regions.
- Decision lists of halfspaces as hypotheses and the iterative region-peeling analysis.

## Depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)
- [The perceptron converges](../../online-learning-and-boosting/perceptron/train-converges.md)

## Sources

- I. Diakonikolas, T. Gouleakis and C. Tzamos, "Distribution-independent PAC learning of halfspaces with Massart noise", Advances in Neural Information Processing Systems 32 (2019), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2019/hash/358aee4cc897452c00244351e4d91f69-Abstract.html) (main theorem).
