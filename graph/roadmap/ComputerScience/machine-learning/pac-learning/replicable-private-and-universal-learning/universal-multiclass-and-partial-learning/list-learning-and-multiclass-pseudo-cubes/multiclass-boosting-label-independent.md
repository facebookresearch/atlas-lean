# Multiclass boosting with label-independent oracle complexity

There is an efficient multiclass boosting algorithm which, for every $\varepsilon, \delta > 0$, every margin $\gamma > 0$, every oracle sample size $m_0 \ge 1$ and every distribution $D$ over $X \times Y$, given a training sample $S \sim D^m$ with $m = \tilde O(m_0/(\gamma^3 \varepsilon))$ and oracle access to a fixed learning rule $W$, makes $\tilde O(1/\gamma^3)$ calls to $W$ and outputs a predictor $\bar H : X \to Y$ such that, with probability at least $1-\delta$, the following holds: if $W$ satisfies the whole-domain hint guarantee below on $S$, then $\Pr_{(x,y) \sim D}[\bar H(x) \ne y] \le \varepsilon$. This assumes the measurability condition below. The confidence $1-\delta$ belongs to the booster; the oracle condition itself allows no failure. Neither bound depends on $|Y|$. In addition, a $\gamma$-weak PAC learner with $0 < \gamma \le 1$ (accuracy at least $\gamma$) yields a $(k-1)$-list PAC learner for the smallest integer $k$ with $1/k < \gamma$, and a $k$-list PAC learner yields, for every $0 < \epsilon < 1/2$, a weak PAC learner with accuracy $(1-2\epsilon)/k$. Hence, if the smallest list size $k(H)$ for which $H$ is list PAC learnable is finite, and $\gamma(H)$ is the supremum of the $\gamma \in [0,1]$ for which $H$ is $\gamma$-weak PAC learnable (a supremum that need not be attained), then $k(H)\,\gamma(H) = 1$; the hypothesis $k(H) < \infty$ excludes the undefined product $\infty \cdot 0$; and a class of finite $k$-DS dimension $d$ is $k$-list PAC learnable with error $\tilde O\big((d^5 k^4 + \log(1/\delta))/m\big)$ by a proof through boosting.

**Whole-domain hint guarantee.** Fix the rule $W$ before drawing $S=((x_i,y_i))_{i=1}^m$. Each hint used by the booster gives a list $L(x)$ of labels at every $x\in X$, including the initial hint $L(x)=Y$. For every such hint of size $k\ge2$ that covers all the sample labels ($y_i\in L(x_i)$ for every $i$), require the following for every distribution $p$ on the sample indices and every draw $T$ of $m_0$ examples from that reweighting. The same rule, given only the whole-domain hint and $T$, returns $h=W(L,T):X\to Y$ satisfying

$$\sum_{i=1}^m p_i\,\mathbf 1\{h(x_i)=y_i\}\ge 1/k+\gamma.$$

Here $1/k=0$ for an infinite hint. The guarantee applies to every such hint used in a call, including the all-label hint; the booster need not call the oracle once the lists have size one.

**Measurability.** Assume the reconstructed predictor’s zero-one loss is jointly measurable in the retained examples and the test point, and take a measurable success event. A fixed rule $W$ alone does not ensure this: it can agree with its input sample and follow a nonmeasurable set elsewhere, which leaves the test error undefined.

## Proof sketch

The booster runs Hedge over the sample, calling the weak learner with the current list function; the weak hypotheses are aggregated into a shorter list of labels per point, since beating a uniform guess from the list certifies that the correct label is among the heavily voted labels. Recursing on the list size (removing at least one label per stage) ends with a single label per point. The analysis is a potential argument on the weights in which $|Y|$ never enters; generalization follows from a sample compression argument, which uses the joint measurability assumed above.

## Depends on

- [List PAC learners and list learnability](list-pac-learner.md)
- [k-pseudo-cubes and the k-DS dimension](k-pseudo-cube.md)
- [The realizable distribution family](../../../sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [Generalization bound for sample compression schemes](../../../../generalization-bounds-and-concentration/generalization-bound-for-sample-compression-schemes.md)

## Related topics

- [The empirical BRG condition](empirical-brg.md) is a comparison only. Its hints are defined on the sample domain, not on all of $X$.

## Sources

- N. Brukhim, A. Daniely, Y. Mansour, S. Moran, "Multiclass Boosting: Simple and Intuitive Weak Learning Criteria", NeurIPS (2023), arXiv:2307.00642, Theorems 1–3 and 5, Lemmas 2 and 3.
- N. Brukhim, A. Daniely, Y. Mansour and S. Moran, [*Multiclass Boosting: Simple and Intuitive Weak Learning Criteria*](https://proceedings.neurips.cc/paper_files/paper/2023/file/050f8591be3874b52fdac4e1060eeb29-Paper-Conference.pdf), NeurIPS 2023, §1.1, Definition 2 and Theorem 1, pp. 3–4, for the empirical comparison and boosting guarantee; see also §3, Theorem 2, p. 7, and the list-hint protocol in the boosting argument.
