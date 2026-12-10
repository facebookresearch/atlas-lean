# Unbiased high-dimensional forecasting algorithm

A forecaster predicts, round after round, an adversarially chosen state in a convex compact subset of $\mathbb{R}^d$. It wants its randomized forecasts to be unbiased conditional on each event of a given family at once. This page asks how small that conditional bias can be made, and at what computational cost per round.

Consider sequential prediction, over rounds $t = 1, \dots, T$, of an adversarially chosen state $s_t$ in a convex compact set $C \subseteq \mathbb{R}^d$. The set is normalized so that $2\max_{y \in C}\|y\|_\infty \le 1$; for a general $C$ every bias bound below is multiplied by $2\max_{y \in C}\|y\|_\infty$, since already a single forecast can be off by that much in a coordinate. At round $t$ the forecaster first sees a context $x_t$. It then chooses a probability distribution $\psi_t$ over $C$ and draws a randomized forecast $\hat s_t \sim \psi_t$. After that, the state $s_t$ is revealed. Here $\hat s_{t,i}$ and $s_{t,i}$ denote the $i$-th coordinates of $\hat s_t$ and $s_t$, for $i \in \{1, \dots, d\}$.

The forecast is required to be unbiased conditional on every event $E$ in a family $\mathcal{E}$ of conditioning events. These events are functions of the context, the history and the forecast, with values in $[0,1]$, written $E(x_t, \hat s_t)$, and $|\mathcal{E}|$ is the number of events. The expected bias of $E$ in coordinate $i$ is $\mathbb{E}\big[\big|\sum_{t \le T} E(x_t, \hat s_t)\,(\hat s_{t,i} - s_{t,i})\big|\big]$. In this quantity the absolute value of the realized sum sits inside the expectation, which is taken over the draws $\hat s_t \sim \psi_t$ for all $t$. Likewise, $\mathbb{E}[E(x_t, \hat s_t)^2]$ is the expectation over $\hat s_t \sim \psi_t$, and $\ln$ is the natural logarithm.

**Theorem.** There is an algorithm achieving expected bias $O\big(\ln(2d|\mathcal{E}|T) + \sqrt{\ln(2d|\mathcal{E}|T)\,\sum_t \mathbb{E}[E(x_t, \hat s_t)^2]}\big)$ for every $E$ and $i$, the expectation being over the randomized forecasts, with per-round time at round $t$ polynomial in $d$, $|\mathcal{E}|$, the cost of evaluating the events and $t$ (polylogarithmic in $t$ when the events are binary and disjoint).

## Proof sketch

The unbiased predictions are obtained by a reduction to a minimax problem in each round. An experts algorithm (the multi-scale multiplicative weights with correction of Chen, Luo and Wei) maintains weights over (coordinate, sign, event) triples measuring the cumulative biases. The forecaster then solves for a distribution over forecasts that is a near-equilibrium of the resulting zero-sum game, which exists by the minimax theorem.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Noarov, R. Ramalingam, A. Roth, S. Xie, "High-Dimensional Prediction for Sequential Decision Making", ICML (2025), arXiv:2310.17651, Theorem 3.1.
