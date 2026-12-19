# Nonuniform learnability and structural risk minimization

For binary classification with the $0$-$1$ loss, a class $\mathcal{H}$ is nonuniformly learnable if and only
if it is a countable union of agnostic PAC learnable classes.

Let $\mathcal{H} = \bigcup_{n \ge 1} \mathcal{H}_n$ where each $\mathcal{H}_n$ has the uniform convergence property
with sample complexity $m^{UC}_{\mathcal{H}_n}$, and let
$\varepsilon_n(m,\delta) = \min\{\varepsilon \in (0,1) : m^{UC}_{\mathcal{H}_n}(\varepsilon, \delta) \le m\}$, assuming this
minimum exists. Let $w : \mathbb{N} \to (0,1]$ satisfy $\sum_n w(n) \le 1$. Then for every $\delta \in (0,1)$, with
probability at least $1-\delta$, for all $n$ and all $h \in \mathcal{H}_n$,
$|L_\mathcal{D}(h) - L_S(h)| \le \varepsilon_n(m, w(n)\delta)$.

For a given confidence parameter $\delta \in (0,1)$ and the weights $w(n) = 6/(\pi^2 n^2)$, the structural risk
minimization rule picks, for a sample $S$ of size $m$, a minimizer over $g \in \mathcal{H}$ of
$L_S(g) + \varepsilon_{n(g)}(m, w(n(g))\delta)$, where $n(g) = \min\{n : g \in \mathcal{H}_n\}$. Fix a distribution
$\mathcal{D}$ and $m \ge 1$. The samples $S$ of size $m$ for which the bound above holds for all $n$ and all
$h \in \mathcal{H}_n$ form a measurable set, the intersection over $n$ of the sets of
$\varepsilon_n(m, w(n)\delta)$-representative samples for $\mathcal{H}_n$, and this set has probability at least
$1-\delta$ under $\mathcal{D}^m$. For each sample $S$ in this set, every minimizer $\hat g$ satisfies
$L_\mathcal{D}(\hat g) \le L_\mathcal{D}(h) + \varepsilon$ for all $\varepsilon \in (0,1)$ and all $h \in \mathcal{H}$ with
$m \ge m^{UC}_{\mathcal{H}_{n(h)}}(\varepsilon/2, w(n(h))\delta)$, however the rule chooses among minimizers. This is a
guarantee for the rule with this $\delta$. Since the rule depends on $\delta$, the guarantee does not say that one such
rule is a nonuniform learner, which must meet the bound for every confidence parameter.

## Depends on

- [Agnostic PAC learnability with one learner for all sample sizes](../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)
- [Uniform convergence property and eps-representative samples](../agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)
- [Nonuniform learnability for binary classification](../nonuniform-learnability.md)

## Proof depends on

- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](../../generalization-bounds-and-concentration/vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)
- [Shattering lower bound for PAC learning](../../generalization-bounds-and-concentration/shattering-lower-bound-for-pac-learning.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 7.2, Theorem 7.4, equation (7.1) and Theorem 7.5. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
