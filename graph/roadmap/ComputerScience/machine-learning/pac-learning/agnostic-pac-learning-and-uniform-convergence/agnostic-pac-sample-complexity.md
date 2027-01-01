# Agnostic PAC learnability with one learner for all sample sizes

Let $H$ be a nonempty hypothesis class and $Z$ a measurable space of examples.
A loss $\ell:H\times Z\to[0,\infty)$ assigns each $h\in H$ a measurable function
$z\mapsto\ell(h,z)$. Write $L_D(h)=\mathbb E_{z\sim D}\ell(h,z)$ for its expected
risk under a probability measure $D$ on $Z$. As a convention of this page, $D$
ranges over the probability measures on $Z$ under which every $h\in H$ has
finite risk (the source quantifies over every distribution on $Z$), and the
sample events are assumed measurable.

The class is **agnostically PAC learnable** for this loss if there are a single
proper learner $A$ and a bound $b:(0,1)^2\to\mathbb N_{\ge 1}$ such that for every
$\varepsilon,\delta\in(0,1)$, every $D$ and every positive integer
$m\ge b(\varepsilon,\delta)$,

$$
\Pr_{S\sim D^m}\!\left[
  L_D(A(S))>\inf_{h\in H}L_D(h)+\varepsilon
\right]\le\delta.
$$

Here $D^m$ is the law of $m$ independent draws from $D$. No hypothesis has to
attain the infimum or have risk zero. The **sample complexity**
$m_H(\varepsilon,\delta)$ is the least threshold at that pair of parameters
among bounds satisfying this requirement.

In the **measurable-learner variant**, $H$ carries a fixed $\sigma$-algebra, and
$A$ must also be a [measurable learner](learners-and-proper-outputs.md): every
$A_m:Z^m\to H$ is measurable for the product $\sigma$-algebra on $Z^m$. The
sample events are still assumed measurable, which is a separate condition. The
sample complexity of this variant is the least threshold over measurable
learners only.

In the representation-independent variant, $A$ may return a hypothesis in a
larger set $H'\supseteq H$. The loss is then extended to
$\ell:H'\times Z\to[0,\infty)$ with $z\mapsto\ell(h,z)$ measurable for every
$h\in H'$, so every possible output has a risk $L_D(h)\in[0,\infty]$; an output
of infinite risk fails the requirement. The infimum still ranges over $H$.

## Depends on

- [Learners and proper outputs for a general loss](learners-and-proper-outputs.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Approximation-estimation (bias-complexity) decomposition](approximation-estimation-decomposition.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Related topics

- [The realizable distribution family](../sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md)
- [The 0-1 loss as an abstract loss](../risk-of-the-0-1-loss/zero-one-loss.md)
- [Agnostic PAC learnability for a general loss](../agnostic-pac-learning/is-agnostic-paclearnable.md): the formulation allowing a separate learner for each accuracy and confidence at some sample size.

## Sources

- S. Shalev-Shwartz and S. Ben-David, [*Understanding Machine Learning: From Theory to Algorithms*](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf), Cambridge University Press, 2014, authors' copy, §1.6 (pp. 27 and 29, sampling and infimum convention), Definition 3.1 and §3.1 (pp. 43 to 44, realizable case and sample complexity), equation (3.3), Definition 3.4 and Remarks 3.1 and 3.2 (pp. 48 to 49, general loss and proper outputs).
