# Polynomial convergence of the structural SVM cutting-plane algorithm

For margin-rescaled structural SVMs, the cutting-plane algorithm adding the most violated constraint terminates after a number of iterations polynomial in $1/\varepsilon$ and independent of the size of the output space.

**Theorem (Tsochantaridis–Joachims–Hofmann–Altun).** Let $\{(x_i,y_i)\}_{i=1}^n$ be training data with outputs in a (possibly exponentially large) set $\mathcal Y$, let $\Psi(x,y)\in\mathbb R^p$ be a joint feature map with $R=\max_{i,y}\|\Psi(x_i,y_i)-\Psi(x_i,y)\|$, and let $\Delta(y_i,y)\in[0,\bar\Delta]$ be a loss with $\Delta(y_i,y_i)=0$. Consider the margin-rescaled structural SVM

$$
\min_{w,\xi\ge0}\ \frac12\|w\|^2+\frac Cn\sum_{i=1}^n\xi_i\quad\text{s.t.}\quad\langle w,\Psi(x_i,y_i)-\Psi(x_i,y)\rangle\ge\Delta(y_i,y)-\xi_i\ \ \forall i,\ \forall y\ne y_i.
$$

The cutting-plane algorithm that, for each $i$, adds to the working set the most violated constraint whenever it is violated by more than $\varepsilon>0$ and re-solves the restricted quadratic program terminates after adding at most

$$
\max\Big\{\frac{2n\bar\Delta}{\varepsilon},\ \frac{8C\bar\Delta R^2}{\varepsilon^2}\Big\}
$$

constraints, and its output satisfies every constraint up to $\varepsilon$, with objective value at most the optimum. For slack rescaling the source proves a bound of the same structure in which the feature-difference norm is replaced by the loss-scaled feature difference; that bound is not reproduced here.

## Expansion

Define the primal and its dual quadratic program, whose dual variables for example $i$ sum to at most $C/n$. Show that adding an $\varepsilon$-violated constraint increases the restricted dual objective by at least $\min\{C\varepsilon/(2n),\varepsilon^2/(8R^2)\}$, by a line search along the new dual coordinate. The dual optimum is at most $C\bar\Delta$, so the number of additions is at most $C\bar\Delta$ divided by that increment, which is the stated maximum. Termination certifies $\varepsilon$-feasibility of all constraints.

## Depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Proof depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Sources

- I. Tsochantaridis, T. Joachims, T. Hofmann and Y. Altun, *Large margin methods for structured and interdependent output variables*, Journal of Machine Learning Research 6 (2005), Section 4 (the cutting-plane algorithm and its iteration bound). [https://jmlr.org/papers/v6/tsochantaridis05a.html](https://jmlr.org/papers/v6/tsochantaridis05a.html)
