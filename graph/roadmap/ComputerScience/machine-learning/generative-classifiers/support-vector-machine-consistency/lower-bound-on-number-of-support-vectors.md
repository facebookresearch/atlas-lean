# Steinwart's lower bound on the number of support vectors

In noisy problems the fraction of training points that are support vectors of a consistent SVM tends to at least twice the Bayes risk, so SVM solutions are not sparse.

**Theorem (Steinwart).** Let $\mathcal X$ be compact, $k$ a universal kernel, and $(X,Y)\in\mathcal X\times\{-1,1\}$ with distribution $P$ such that $P_X$ has no atoms. Let $f_{D_n,\lambda_n}=\sum_i\alpha_ik(X_i,\cdot)+b$ be the hinge-loss SVM solution with regularization $\lambda_n$ satisfying the consistency conditions ($\lambda_n\to0$, $n\lambda_n^2/\log n\to\infty$), and let $\#SV(f_{D_n,\lambda_n})=\#\{i:\alpha_i\ne0\}$. Then for every $\varepsilon>0$,

$$
\mathbb P\Big(\frac{\#SV(f_{D_n,\lambda_n})}{n}\ge2L^*-\varepsilon\Big)\to1,
$$

where $L^*$ is the Bayes risk. More generally, for SVMs with other convex losses the lower bound is $P_X(\{x:0<\eta(x)<1\})$ or the analogous noise mass determined by the loss, which for the least-squares loss is the whole noisy region.

## Expansion

Use the representer form and the KKT conditions to show that every misclassified or margin-violating training point is a support vector. Show via consistency that the SVM's decision function approximates the Bayes sign, so the fraction of training points with $Y_i f(X_i)<1$ approaches at least the noise mass contributing $2L^*$. Handle the non-atomic assumption to avoid concentration of support vectors at atoms.

## Depends on

- [The support vector expansion](../../supervised-learning/logistic-regression-and-support-vector-machines/exists-eq-kernel-expansion-of-is-minimiz.md)

## Proof depends on

- [The support vector expansion](../../supervised-learning/logistic-regression-and-support-vector-machines/exists-eq-kernel-expansion-of-is-minimiz.md)
- [Steinwart's universal consistency of support vector machines](universal-consistency-of-support-vector-machines.md)

## Sources

- I. Steinwart, *Sparseness of support vector machines*, Journal of Machine Learning Research 4 (2003), main lower-bound theorems. [https://jmlr.org/papers/v4/steinwart03a.html](https://jmlr.org/papers/v4/steinwart03a.html)
