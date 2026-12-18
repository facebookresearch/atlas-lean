# VC classes are adversarially robustly learnable, but only improperly

Montasser, Hanneke and Srebro showed that every class of finite VC dimension is adversarially robustly PAC learnable under any perturbation set, with sample complexity bounded in terms of the dual VC dimension, but that some such classes are not robustly learnable by any proper learner.

**Theorem (Montasser–Hanneke–Srebro, 2019).** Let $\mathcal{H} \subseteq \{0,1\}^X$ have VC dimension $d$ with $1 \le d < \infty$ (a nonempty class of VC dimension $0$ consists of a single function, which is trivially robustly learnable) and dual VC dimension $d^*$ (the VC dimension of the dual class $\{h \mapsto h(x) : x \in X\}$, so $d^* < 2^{d+1}$), and let $\mathcal{U} : X \to 2^X$ be a perturbation map with $x \in \mathcal{U}(x)$. The robust loss of $h$ on $(x, y)$ is $\sup_{z \in \mathcal{U}(x)}\mathbf{1}[h(z) \ne y]$, and the robust risk of $h$ under a distribution $D$ on $X \times \{0, 1\}$ is its expectation. For this to be a probability the robust loss must be measurable; in general it need not be, even for a measurable $h$ (on an interval with an extra point $z$, take $h = \mathbf{1}_{\{z\}}$ and $\mathcal{U}(x) = \{x, z\}$ on a nonmeasurable set $A$ and $\{x\}$ elsewhere: for label $0$ the robust loss is $\mathbf{1}_A$). The upper bound is therefore stated for a countable domain $X$, with the discrete $\sigma$-algebra, where every predictor $X \to \{0, 1\}$, including every predictor the improper learner outputs, has a measurable robust loss. In the realizable robust setting (some $h \in \mathcal{H}$ has robust risk $0$ under the distribution), there is an improper learner that, for all $\varepsilon, \delta \in (0, 1)$, outputs with probability $1 - \delta$ a predictor with robust risk at most $\varepsilon$. If $d^* = 0$, every $h \in \mathcal{H}$ is constant on $X$ (a nonconstant $h$ would make the singleton $\{h\}$ shattered by the dual class), so the robust loss of a constant predictor equals its ordinary loss, realizability means the label is almost surely a constant $c$ with $c \equiv h \in \mathcal{H}$, and outputting the constant label of a single example succeeds with probability $1$ from $m = 1$ example (for example $\mathcal{H} = \{h_0 \equiv 0, h_1 \equiv 1\}$ has $d = 1$ and $d^* = 0$). If $d^* \ge 1$, the learner uses

$$
m = O\left(\frac{d\,d^*}{\varepsilon}\log^2\frac{d\,d^*}{\varepsilon} + \frac1\varepsilon\log\frac1\delta\right)
$$

examples (so $2^{O(d)}/\varepsilon$ up to logarithmic factors). Only the realizable robust setting is claimed here. Moreover, there are a class $\mathcal{H}$ on $X = \mathbb{R}^p$ with VC dimension $1$ and a perturbation map $\mathcal{U}$ (closed balls of a fixed radius for a metric) such that no proper learner (one that always outputs an element of $\mathcal{H}$) robustly PAC learns $\mathcal{H}$ with respect to $\mathcal{U}$ with any finite sample size; the hard distributions have finite support, so all robust risks involved are finite sums and measurability does not arise.

## Expansion

The improper learner combines robust empirical risk minimization on an inflated sample with boosting and sample compression: run a robust ERM on subsamples to obtain weak robust learners, boost them (a variant of $\alpha$-Boost) into a majority vote that is robustly correct on the whole sample, and then sparsify the vote using the dual VC dimension of the base class (a finite set of base predictors whose majority approximates the vote on all perturbations), which yields a sample compression scheme of size $O(dd^*\log(\cdot))$. Generalization follows from compression-based bounds. The impossibility of proper learning constructs a class of VC dimension $1$ and a perturbation map together with a family of robustly realizable distributions, and shows by an averaging argument over this family that *every* proper learner (every map from samples to $\mathcal{H}$, not only robust ERM) has, on some distribution of the family and for every sample size, expected robust risk bounded below by a constant, because the perturbation sets of the support points overlap so that each hypothesis in $\mathcal{H}$ fails robustly on a constant fraction of them.

Key unstated prerequisites needed before this node is ready for formalization:

- Robust loss with respect to a perturbation map and robust PAC learnability.
- Dual VC dimension and the sparsification of majority votes.
- Sample compression schemes and their generalization bounds.

## Depends on

- [Adversarial robust risk and Lipschitz-margin certificates](adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Proof depends on

- [Adversarial robust risk and Lipschitz-margin certificates](adversarial-robust-risk-and-lipschitz-margin-certificates.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Sources

- O. Montasser, S. Hanneke and N. Srebro, "VC classes are adversarially robustly learnable, but only improperly", Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 2512–2530, [proceedings.mlr.press](https://proceedings.mlr.press/v99/montasser19a.html) (main upper bound and Theorem 1, the proper-learning impossibility, whose hard distributions are finitely supported on points of $\mathbb{R}^p$ with ball perturbations; arXiv:1902.04217).
