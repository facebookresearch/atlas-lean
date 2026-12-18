# AdaBoost does not always maximize the margin

AdaBoost viewed as a dynamical system can converge to cycles whose asymptotic margin is strictly smaller than the maximum margin, so AdaBoost need not maximize the margin.

**Theorem (Rudin–Daubechies–Schapire).** Consider AdaBoost on a finite training set $\{(x_i,y_i)\}_{i=1}^m$ with a finite base class $\{h_1,\dots,h_n\}$, encoded by the matrix $M_{ij}=y_ih_j(x_i)\in\{-1,1\}$, and with the optimal-case weak learner choosing $j_t\in\arg\max_j(d_t^\top M)_j$ (ties broken by a fixed rule). Let $\lambda_t$ be the unnormalized combination after $t$ rounds and define its margin $\mu(\lambda_t)=\min_i(M\lambda_t)_i/\|\lambda_t\|_1$, and $\rho=\max_{\|\lambda\|_1=1,\lambda\ge0}\min_i(M\lambda)_i>0$ the maximum margin. Then:

1. the weight vectors $d_t$ evolve by an explicit iterated map on the simplex, and for some matrices $M$ this map has stable periodic cycles to which $d_t$ converges;
2. along such a cycle the margin $\mu(\lambda_t)$ converges to an explicitly computable limit;
3. there exist $M$ for which this limit is strictly less than $\rho$; hence AdaBoost does not in general converge to a maximum-margin combination.

## Expansion

Express one AdaBoost round as a map on the simplex of example weights and derive its closed form in terms of the selected column's edge. Analyze small examples ($3\times3$ and larger cyclic matrices) to exhibit stable cycles, computing the cycle and its stability. Compute the asymptotic margin along a cycle from the cycle's edges, and compare with the maximum margin obtained by linear programming on the same matrix.

## Depends on

- [The training margin error](../../online-learning-and-boosting/adaboost/margin-err.md)
- [Exponential decay of AdaBoost's empirical margin distribution](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/adaboost-empirical-margin-decay.md)

## Proof depends on

- [The training margin error](../../online-learning-and-boosting/adaboost/margin-err.md)
- [Exponential decay of AdaBoost's empirical margin distribution](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/adaboost-empirical-margin-decay.md)

## Sources

- C. Rudin, I. Daubechies and R. E. Schapire, *The dynamics of AdaBoost: cyclic behavior and convergence of margins*, Journal of Machine Learning Research 5 (2004), main theorems on cycles and margins. [https://jmlr.org/papers/v5/rudin04a.html](https://jmlr.org/papers/v5/rudin04a.html)
