# Support vector certificate for homogeneous hard-margin SVM

Let $d,m\ge 1$ be integers. For a sample $((x_i,y_i))_{i=1}^m$ in $\mathbb R^d\times\{-1,1\}$ write $z_i=y_i x_i$ for the signed feature vectors. Assume complete linear separability: some $v\in\mathbb R^d$ satisfies $\langle v,z_i\rangle>0$ for every $i$.

A vector $w\in\mathbb R^d$ solves the homogeneous hard-margin SVM program if and only if $\langle w,z_i\rangle\ge 1$ for all $i$ and there exist real coefficients $\alpha_1,\ldots,\alpha_m$ such that

$$
w=\sum_{i=1}^m\alpha_i z_i,\qquad
\alpha_i\ge 0,\qquad
\alpha_i=0\ \text{if }\langle w,z_i\rangle>1
\quad (1\le i\le m).
$$

The support vectors are the examples with $\langle w,z_i\rangle=1$. The certificate allows a zero coefficient even at equality.

## Depends on

- [Hard-margin SVM programs](hard-margin-svm-programs.md)
- [Signed Vec](../../implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/signed-vec.md)
- [Is Completely Separable](../../implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/is-completely-separable.md)

## Proof depends on

- [Slater's theorem, multiplier form](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/exists-multiplier-of-slater.md)
- [Lagrangian lower bound](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/lagrangian-le-of-feasible.md)
- [Derivative of the Lagrangian](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/has-fderiv-at-lagrangian.md)
- [Fermat's theorem in normed spaces](../../../../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md)
- [Sufficiency of the KKT conditions for convex problems](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/kkt-sufficient.md)

## Sources

- D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro, *The Implicit Bias of Gradient Descent on Separable Data*, Journal of Machine Learning Research 19 (2018), §2, signed features and Assumption 1 (p. 2), (4) and (6) (p. 4), discussion of degenerate data (p. 5). <https://jmlr.org/papers/volume19/18-188/18-188.pdf>
