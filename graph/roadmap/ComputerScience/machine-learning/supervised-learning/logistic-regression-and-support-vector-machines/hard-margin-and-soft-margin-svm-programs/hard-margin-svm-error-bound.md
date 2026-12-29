# Margin bound for homogeneous hard-margin SVM

Let $d,m\ge 1$ be integers, $\gamma>0$, $\rho>0$ and $0<\delta<1$. Suppose a distribution $D$ on $\mathbb R^d\times\{-1,1\}$ is separable with a $(\gamma,\rho)$-margin by a homogeneous halfspace: for some unit vector $u\in\mathbb R^d$, both $y\langle u,x\rangle\ge\gamma$ and $\|x\|_2\le\rho$ hold almost surely under $D$.

Let $S=((x_i,y_i))_{i=1}^m$ consist of $m$ independent draws from $D$. With probability at least $1-\delta$ over $S$, every homogeneous hard-margin SVM solution $w_S$ on $S$ has 0-1 error on an independent example $(x,y)\sim D$ satisfying

$$
\Pr_{(x,y)\sim D}\!\left[y\langle w_S,x\rangle\le 0\right]
\le \sqrt{\frac{4(\rho/\gamma)^2}{m}}
   + \sqrt{\frac{2\ln(2/\delta)}{m}}.
$$

A zero score counts as an error. The page does not assume that a solution exists or is unique; on a sample with no solution the statement holds vacuously.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Separability with a margin and a radius bound](separability-with-margin-and-radius.md)
- [Hard-margin SVM programs](hard-margin-svm-programs.md)
- [The 0-1 loss as an abstract loss](../../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)

## Proof depends on

- [The ramp cost](../../../generalization-bounds-and-concentration/rademacher-complexity/ramp.md)
- [The ramp dominates the zero-one loss](../../../generalization-bounds-and-concentration/rademacher-complexity/indicator-le-ramp.md)
- [The ramp $\rho_\theta$ is $1/\theta$-Lipschitz](../../../generalization-bounds-and-concentration/rademacher-complexity/lipschitz-with-ramp.md)
- [Generalization bound for norm-bounded linear predictors with Lipschitz loss](../../../generalization-bounds-and-concentration/generalization-bound-for-norm-bounded-linear-predictors-with.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §12.3, p. 167 (0-1 loss); §15.1.2, Theorem 15.4, p. 206; §26.3, Theorem 26.12 and (26.19), p. 384, and proof of Theorem 26.13, p. 385. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
