# Alternating-series bounds for the line-of-descent probabilities

Let $\theta>0$ and $t>0$ be real. The mutation line count starts from infinity,
jumps from each positive integer $k$ to $k-1$ at rate $k(k+\theta-1)/2$ and
stays at zero once there. For each integer $m\ge0$, write $q_m^\theta(t)$ for
its probability of being at $m$ at time $t$. With $b_k(m)$ the magnitude of
term $k$ in the [entrance series](transition-probabilities-q-theta-n-t-of-the-non.md),
including $b_0(0)=1$, write

$$
q_m^\theta(t)=\sum_{k=m}^\infty(-1)^{k-m}b_k(m),\qquad
S_K(m)=\sum_{k=m}^K(-1)^{k-m}b_k(m)\quad(K\ge m).
$$

Let $C_m$ be the least integer $i\ge0$ with $b_{m+i+1}(m)<b_{m+i}(m)$.
For every integer $K\ge m+C_m$,

$$
0<(-1)^{K-m}\bigl(S_K(m)-q_m^\theta(t)\bigr)<b_{K+1}(m).
$$

Over this range, the sums with $K-m$ even decrease strictly to $q_m^\theta(t)$
from above, and those with $K-m$ odd increase strictly to it from below.

## Depends on

- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)

## Proof depends on

- [Decreasing tails of the line-of-descent series](line-of-descent-series-cutoffs.md)
- [Ratio of successive line-of-descent coefficients](line-count-coefficient-ratio.md)
- [Decay of the line-of-descent coefficient ratios](line-count-ratio-decay.md)
- [Uniform cutoff for strict decrease of line-of-descent coefficients](line-count-uniform-decrease-cutoff.md)
- [Parity brackets for a decreasing alternating series](alternating-sum-parity-brackets.md)

## Expansion

The bounds use parity relative to $m$, even when the decreasing tail starts
at an odd offset. The [exact sampler](exact-sampling-of-the-mutation-line-count.md)
uses the two parities to test a cumulative probability.

For exact inversion, establish the cumulative brackets of equation (9) by adding the individual parity bounds through each nonnegative integer M, allowing a separate starting truncation for each line count. Justify the stopping and output rules of Algorithm 2: the cumulative probabilities tend to one, a uniform draw almost surely equals none of the countably many cumulative probabilities, and the converging brackets therefore certify the first crossing after finitely many coefficient evaluations almost surely.

## Sources

The bounds are derived here from the entrance series and the decreasing-tail
result. The inherited reference for the series notation is P. A. Jenkins and
D. Spanò, *Exact simulation of the Wright–Fisher diffusion*, Annals of Applied
Probability 27 (2017), 1478–1509, <https://doi.org/10.1214/16-AAP1236>,
Section 2.2, equation (5) (not read; unverified).
