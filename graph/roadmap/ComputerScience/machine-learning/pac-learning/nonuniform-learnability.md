# Nonuniform learnability for binary classification

Let $X$ be a measurable space and $\mathcal H$ a class of measurable classifiers $X\to\{0,1\}$, with the label set given the discrete sigma algebra. A learner $A$ maps each nonempty finite sequence $S$ of labeled examples to a measurable binary classifier $A(S)$, not necessarily in $\mathcal H$. For a probability distribution $\mathcal D$ on $X\times\{0,1\}$ and a classifier $g$, let $L_{\mathcal D}(g)=\Pr_{(x,y)\sim\mathcal D}[g(x)\ne y]$ be its population $0$–$1$ risk.

The learner $A$ is a nonuniform learner for $\mathcal H$ if there is a function $M:(0,1)^2\times\mathcal H\to\{1,2,\ldots\}$ such that for every $\varepsilon,\delta\in(0,1)$, every fixed comparator $h\in\mathcal H$, every distribution $\mathcal D$ as above, and every integer $m\ge M(\varepsilon,\delta,h)$, the event below is measurable and satisfies

$$
\Pr_{S\sim\mathcal D^m}\!\left[L_{\mathcal D}(A(S))\le L_{\mathcal D}(h)+\varepsilon\right]\ge 1-\delta.
$$

Here $\mathcal D^m$ is the law of $m$ independent labeled examples, each drawn from $\mathcal D$. The same learner and threshold function must work for every distribution, but the probability guarantee is for each fixed comparator separately. The class $\mathcal H$ is nonuniformly learnable if it admits such a learner.

## Depends on

- [Learners and agnostic PAC learnability](agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Proof depends on

None.

## Sources

- S. Shalev-Shwartz and S. Ben-David, Understanding Machine Learning: From Theory to Algorithms, Cambridge University Press (2014), author copy, Section 7.1, Definition 7.1, p. 84. https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf
