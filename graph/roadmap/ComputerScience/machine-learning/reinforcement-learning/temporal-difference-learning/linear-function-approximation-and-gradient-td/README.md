# Temporal-difference learning with linear function approximation

Convergence and divergence of temporal-difference learning with linear features: the Tsitsiklis-Van Roy projected fixed point, Baird's off-policy counterexample, gradient-TD methods, and finite-time error bounds.

- [Baird's counterexample: divergence of off-policy TD with linear features](baird-counterexample-off-policy-divergence.md)
- [Convergence of gradient temporal-difference methods (GTD2 and TDC)](convergence-of-gradient-temporal-difference-methods.md)
- [Stationary norm and TD($\lambda$) return operator](td-lambda-return-operator.md)
- [A Markov transition is nonexpansive in the stationary norm](transition-nonexpansive-in-stationary-norm.md)
- [Series for the expected discounted transition cost](discounted-cost-series-in-stationary-norm.md)
- [Contraction of the TD($\lambda$) return operator](td-lambda-return-contraction.md)
- [The discounted cost is the unique fixed point of the TD($\lambda$) return operator](td-lambda-return-fixed-point.md)
- [Projected TD($\lambda$) fixed point and approximation error](projected-td-lambda-fixed-point.md)
- [Almost sure convergence of linear TD($\lambda$) on a finite chain](online-linear-td-lambda-convergence.md)
- [Finite-time error bounds for TD learning with linear function approximation](finite-time-analysis-of-linear-td.md)

The endpoint $\lambda=1$ uses the full discounted cost rather than a terminal estimate. Tsitsiklis and Van Roy discuss this endpoint as a limit from below. They also compare sampling along one trajectory with a variant of TD(0) that samples starting states independently. Their divergence result for the latter concerns the norm of the mean parameter, not almost sure divergence.

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §III-B, p. 677 (endpoint), and §IX, Theorem 3, pp. 686-687 (independent sampling). <https://doi.org/10.1109/9.580874>
