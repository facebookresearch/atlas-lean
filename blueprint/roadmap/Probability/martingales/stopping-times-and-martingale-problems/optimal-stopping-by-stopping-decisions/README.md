# Optimal stopping by sequences of stopping decisions

This card is about discrete time with a finite horizon $N$. Let $X_0, \dots, X_N$ be a Markov process in $\mathbb{R}^d$ that also satisfies Assumption (M) of the definition page
(conditioning an integrable function of the future path on the past reduces to conditioning on the present state), and let
$g(n, X_n)$ be an integrable reward. Under (M), a stopping time built from measurable 0-1 decision functions $f_{n+1}, \dots, f_N$ of
the current state can be extended by one more decision function $f_n$ so that the loss against the optimal value $V_n$ is no larger
than the loss of the given stopping time against $V_{n+1}$; by backward induction, an optimal stopping time is a sequence of such
decisions.

## Idea

Under (M), the conditional expected reward of continuing with the decisions already chosen for later dates is a function of the
current state, so the decision at each date compares two functions of the current state. Becker, Cheridito and Jentzen represent each
0-1 decision by a neural network and train the networks backward from the last date; the theorems on this card show that restricting
to stopping times of this form loses nothing under (M).

## Statements

- [Stage-wise improvement of stopping times built from decisions](stagewise-improvement-of-decision-stopping-times.md)
- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [An optimal stopping time made of stopping decisions](optimal-stopping-time-from-decisions.md)

## Background

- [Optimal stopping and the Snell envelope](../../optimal-stopping-and-the-snell-envelope/README.md): the classical solution of the finite-horizon problem

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 2.1 (equations (1)–(7), Theorem 1, Remarks 2 and 3).
