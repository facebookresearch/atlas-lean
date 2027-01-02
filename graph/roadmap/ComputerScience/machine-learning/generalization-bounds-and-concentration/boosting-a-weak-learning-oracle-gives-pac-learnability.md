# Boosting a weak-learning oracle gives PAC learnability

Let $X$ be a domain, $\mathcal{H}$ a class of functions $X \to \{\pm 1\}$, and $B$ a base class of functions $X \to \{\pm 1\}$ of finite VC dimension $d \ge 3$, the largest size of a finite set $C \subseteq X$ on which the restrictions of the members of $B$ give all $2^{|C|}$ labelings. Fix $\gamma \in (0, 1/2)$, and suppose that for every $\delta_0 \in (0, 1)$ there is a [$\gamma$-weak-learning oracle for $\mathcal{H}$ over $B$](weak-learning-oracle-over-a-base-class.md) with failure probability $\delta_0$.

For $\varepsilon, \delta \in (0, 1)$ let $T = \lceil \ln(2/\varepsilon) / (2\gamma^2) \rceil$, and run AdaBoost for $T$ rounds on a training set $S$ of $m$ examples, calling in each round an oracle with failure probability $\delta_0 = \delta / (2T)$, each call using internal randomness independent of the earlier calls and of the sample. Assume that the oracle's choices, the events of the run and the true error of the output are jointly measurable in the sample and this randomness. (An oracle may otherwise choose between consistent hypotheses by a nonmeasurable test of the first example, and the failure event below need not have a probability.) Its output is

$$
h_S(x) = \operatorname{sign}\Bigl(\sum_{t=1}^{T} w_t h_t(x)\Bigr), \qquad w_t = \tfrac{1}{2} \ln\bigl(1/\varepsilon_t - 1\bigr),
$$

where $h_t \in B$ is the oracle's hypothesis and $\varepsilon_t$ its weighted error in round $t$. If some round's hypothesis has weighted error $\varepsilon_t = 0$ or $\varepsilon_t = 1$, the weight $w_t$ is not defined; AdaBoost then stops at the first such round and outputs $h_S = h_t$ if $\varepsilon_t = 0$ and $h_S = -h_t$ if $\varepsilon_t = 1$. Here $\operatorname{sign}(z) = 1$ for $z > 0$ and $\operatorname{sign}(z) = -1$ for $z \le 0$, as in the weighted-vote class. Write $L(B, T)$ for the class of the functions $x \mapsto \operatorname{sign}(\sum_{t=1}^{T} w_t h_t(x))$ with $w \in \mathbb{R}^T$ and $h_1, \dots, h_T \in B$, and $L_S(h) = \frac1m \bigl|\{i : h(x_i) \ne y_i\}\bigr|$ for the training error of a function $h : X \to \{\pm 1\}$ on $S = ((x_1, y_1), \dots, (x_m, y_m))$.

1. For every training set $S$ labeled by $\mathcal{H}$, with probability at least $1 - T\delta_0 = 1 - \delta/2$ over the oracle's randomness every round's hypothesis has weighted error at most $1/2 - \gamma$, and then $L_S(h_S) \le e^{-2\gamma^2 T} \le \varepsilon/2$.
2. If the class $L(B, \max(T, 3))$ satisfies the measurability hypothesis of [VC classes have uniform convergence](vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md), there is a sample size $m(\varepsilon, \delta)$ with the following property. For every $m \ge m(\varepsilon, \delta)$, every distribution $\mathcal{D}$ on $X$ and every labeling function $f : X \to \{\pm 1\}$ such that some $h \in \mathcal{H}$ has $\Pr_{x \sim \mathcal{D}}[h(x) \ne f(x)] = 0$: if $S$ consists of $m$ i.i.d. examples $(x_i, f(x_i))$ with $x_i \sim \mathcal{D}$, then with probability at least $1 - \delta$ over the sample and the oracle's randomness, $\Pr_{x \sim \mathcal{D}}[h_S(x) \ne f(x)] \le \varepsilon$.

In particular, if these measurability assumptions hold for every $\varepsilon$ and $\delta$, that is, for every number of rounds $T$ that occurs, $\mathcal{H}$ is PAC learnable in the realizable setting by the randomized learner above.

## Depends on

- [Weak-learning oracle over a base class](weak-learning-oracle-over-a-base-class.md)
- [AdaBoost's weights](../online-learning-and-boosting/adaboost/dist.md)
- [AdaBoost's combined score](../online-learning-and-boosting/adaboost/score.md)
- [Weighted Vote Class](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/weighted-vote-class.md)
- [The realizable distribution family](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md)
- [VC classes have uniform convergence](vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)

## Proof depends on

- [AdaBoost training error under a uniform edge on the executed rounds](../online-learning-and-boosting/adaboost/train-err-le-exp-of-round-errors.md)
- [Vc Dim weighted Vote le](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-dim-weighted-vote-le.md)
- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)

## Proof outline

If AdaBoost stops early at round $t$, its output has training error $0$, because AdaBoost's weights on the examples stay positive: with $\varepsilon_t = 0$, $h_t$ is correct on every example, and with $\varepsilon_t = 1$, $-h_t$ is. The output lies in $L(B, T)$, with weight $1$ or $-1$ on $h_t$ and $0$ on the other voters; otherwise $h_S$ lies in $L(B, T)$ by definition. In every case the output lies in $L(B, T)$. Since each call fails with probability at most $\delta_0$ given the earlier rounds, the union bound shows that the probability that the oracle fails in some round is at most $T\delta_0 = \delta/2$; when it never fails and AdaBoost does not stop early, every executed round has $0 < \varepsilon_t \le 1/2 - \gamma$, and the training-error bound gives $L_S(h_S) \le e^{-2\gamma^2 T} \le \varepsilon/2$, by the choice of $T$. The VC dimension of $L(B, T)$ is at most $T(d + 1)(3 \log(T(d+1)) + 2)$ when $T, d \ge 3$. Since $L(B, T) \subseteq L(B, \max(T, 3))$, by giving the extra voters weight $0$, one may take $T \ge 3$. So by uniform convergence, for $m$ of order $(T(d+1) \log(T(d+1)) + \log(1/\delta)) / \varepsilon^2$, with probability at least $1 - \delta/2$ every member of $L(B, T)$ has true error within $\varepsilon/2$ of its training error. A final union bound gives error at most $\varepsilon$ with probability at least $1 - \delta$.

## Background

- [Weak learnability implies PAC learnability](../pac-learning/weak-learnability/is-paclearnable-realizable-family.md): Schapire's equivalence of weak and strong learnability, in its sample-complexity form, proved by his recursive construction rather than by AdaBoost.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Section 10.2 (AdaBoost, with the weight $w_t = \frac{1}{2}\log(1/\varepsilon_t - 1)$), Theorem 10.2 (training error at most $e^{-2\gamma^2 T}$ when every round's weighted error is at most $1/2 - \gamma$), Remark 10.2 (the union bound over the oracle's failures, and invoking the weak learner with a small failure probability), equation (10.4) and Lemma 10.3 (the class $L(B, T)$ and its VC dimension), Section 10.3 (the estimation error of AdaBoost is small when the base class has low VC dimension), and Theorem 6.8 (the sample complexities of uniform convergence and of PAC learning for a class of finite VC dimension). <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- Y. Freund and R. E. Schapire, "A decision-theoretic generalization of on-line learning and an application to boosting", *J. Comput. System Sci.* 55 (1997), 119–139, Section 4.3, read in the authors' copy of December 19, 1996: the paragraph after Theorem 8, which combines Theorem 7 (Vapnik's uniform deviation bound) with Theorem 8 (the VC dimension of linear thresholds of $T$ base hypotheses) to bound the generalization error of AdaBoost's output in terms of its training error, the sample size, the VC dimension of the base class and the number of rounds.
- R. E. Schapire, "The boosting approach to machine learning: an overview", in *Nonlinear Estimation and Classification*, Lecture Notes in Statistics 171, Springer, 2003, 149–171, Sections 3 and 4, read in the authors' copy. Section 3 (p. 5 of that copy) combines training and generalisation bounds to explain boosting. <https://rob.schapire.net/papers/msri.pdf>
