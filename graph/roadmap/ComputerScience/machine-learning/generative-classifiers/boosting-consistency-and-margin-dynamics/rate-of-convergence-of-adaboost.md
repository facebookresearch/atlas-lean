# Rate of convergence of AdaBoost's exponential loss

Without any weak-learning assumption, AdaBoost's empirical exponential loss comes within $\varepsilon$ of any comparator of $\ell^1$-norm $B$ after polynomially many rounds in $B$ and $1/\varepsilon$.

**Theorem (Mukherjee–Rudin–Schapire).** Consider AdaBoost with an exact (optimal) weak learner on a finite training set and a finite or compact base class, and let $\hat L(\lambda)=\frac1m\sum_i\exp(-(M\lambda)_i)$ be the empirical exponential loss of a combination $\lambda$. Then:

1. for every comparator $\lambda^*$ with $\|\lambda^*\|_1\le B$ and every $\varepsilon>0$, AdaBoost's iterate satisfies $\hat L(\lambda_t)\le\hat L(\lambda^*)+\varepsilon$ after at most $t=O(B^6/\varepsilon^5)$ rounds;
2. there is a data-dependent constant $C$ such that $\hat L(\lambda_t)\le\inf_\lambda\hat L(\lambda)+\varepsilon$ after at most $C/\varepsilon$ rounds, even when the infimum is not attained;
3. the dependence on $B$ cannot be removed: there are examples in which the number of rounds needed to come within $\varepsilon$ of a comparator of norm $B$ grows polynomially in $B$.

## Expansion

Relate the per-round decrease of $\hat L$ to the edge of the chosen base classifier, and lower bound the edge in terms of the current suboptimality relative to $\lambda^*$ and $\|\lambda^*\|_1$. Solve the resulting recurrence to get the polynomial rate. For the $C/\varepsilon$ rate, decompose the training set into a part where the loss can be driven to zero and a part where a finite minimizer exists, and analyze both. The lower bound is an explicit small example.

## Depends on

- [One AdaBoost round multiplies the exponential loss by $2\sqrt{\varepsilon_T(1-\varepsilon_T)}$](../../online-learning-and-boosting/adaboost/exp-loss-score-succ.md)

## Proof depends on

- [One AdaBoost round multiplies the exponential loss by $2\sqrt{\varepsilon_T(1-\varepsilon_T)}$](../../online-learning-and-boosting/adaboost/exp-loss-score-succ.md)

## Sources

- I. Mukherjee, C. Rudin and R. E. Schapire, *The rate of convergence of AdaBoost*, Journal of Machine Learning Research 14 (2013), main theorems. [https://jmlr.org/papers/v14/mukherjee13b.html](https://jmlr.org/papers/v14/mukherjee13b.html)
