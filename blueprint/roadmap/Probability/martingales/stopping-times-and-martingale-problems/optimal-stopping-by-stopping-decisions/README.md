# Optimal stopping by sequences of stopping decisions

This card is about discrete time with a finite horizon $N$. Let $X_0, \dots, X_N$ be a Markov process in $\mathbb{R}^d$ with respect to its
natural filtration, let $g(n, X_n)$ be an integrable reward, and let $V_n$ be the supremum of $E\,g(\tau, X_\tau)$ over the stopping times $\tau$
with $n \le \tau \le N$. A stopping time built from measurable 0-1 decision functions $f_{n+1}, \dots, f_N$ of the current state can be
extended by one more decision function $f_n$ so that the loss against $V_n$ is no larger than the loss of the given stopping time against
$V_{n+1}$; by backward induction, an optimal stopping time is a sequence of such decisions.

## Idea

By the Markov property, the conditional expected reward of continuing with the decisions already chosen for later dates is a function of the
current state, so the decision at each date compares two functions of the current state. Becker, Cheridito and Jentzen represent each
0-1 decision by a neural network and train the networks backward from the last date; the theorems on this card show that restricting
to stopping times of this form loses nothing.

## Statements

- [Stage-wise improvement of stopping times built from decisions](stagewise-improvement-of-decision-stopping-times.md)
- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [An optimal stopping time made of stopping decisions](optimal-stopping-time-from-decisions.md)
- [Neural-network stopping decisions approximate optimal decisions](network-stopping-decisions.md)
- [Neural-network stopping times are nearly optimal](network-stopping-times-are-nearly-optimal.md)
- [Backward training of network stopping decisions](backward-training-of-network-stopping-decisions.md)
- [Lower and upper bounds for the optimal stopping value](dual-bounds-for-the-optimal-stopping-value.md)
- [Monte Carlo estimate of the value of a stopping rule](monte-carlo-lower-bound-for-the-stopping-value.md)
- [Martingale part of the value process of a stopping rule](martingale-part-of-the-value-of-a-stopping-rule.md)
- [Nested Monte Carlo upper bound for the optimal stopping value](nested-monte-carlo-upper-bound-for-the-stopping-value.md)
- [Asymptotic confidence interval for the optimal stopping value](confidence-interval-for-the-optimal-stopping-value.md)
- [Optimally stopping a fractional Brownian motion on a grid](fractional-brownian-motion-stopped-on-a-grid.md)
- [Conditioning a function of the future on the present](conditioning-a-function-of-the-future-on-the-present.md)

## Background

- [Optimal stopping and the Snell envelope](../../optimal-stopping-and-the-snell-envelope/README.md): the classical solution of the finite-horizon problem

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 2.1 (equations (1)–(7), Theorem 1, Remarks 2 and 3).
