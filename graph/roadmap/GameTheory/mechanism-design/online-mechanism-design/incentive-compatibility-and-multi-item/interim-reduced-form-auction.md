# Interim reduced form of an auction

The interim reduced form of a single-object auction records each bidder's conditional winning probability by type. Under independent private values and quasilinear utility, it combines with interim expected payments to determine revenue and Bayesian incentive constraints.

**Setting.** A single indivisible object is allocated among $n\ge 1$ bidders. Bidder $i$ has a finite type set $T_i$ and types are independent with probabilities $f_i(t_i)>0$. An allocation rule is a map $q:T\to[0,1]^n$, $T=T_1\times\dots\times T_n$, with

$$
\sum_{i=1}^n q_i(t)\le 1\qquad\text{for every }t\in T,
$$

so the object may remain unallocated.

**Definition (Interim reduced form).** The reduced form of $q$ is the profile $Q=(Q_1,\dots,Q_n)$ with

$$
Q_i(t_i)=\sum_{t_{-i}\in T_{-i}}q_i(t_i,t_{-i})\prod_{j\ne i}f_j(t_j),\qquad t_i\in T_i .
$$

A profile $Q$ with values in $[0,1]$ is feasible if it is the reduced form of some allocation rule.

**Border's characterization.** A profile $Q$ is feasible if and only if for all subsets $S_i\subseteq T_i$

$$
\sum_{i=1}^n\sum_{t_i\in S_i}f_i(t_i)\,Q_i(t_i)\le 1-\prod_{i=1}^n\Bigl(1-\sum_{t_i\in S_i}f_i(t_i)\Bigr).
$$

The left side is the probability that the winner is a bidder whose type lies in its set $S_i$, and the right side is the probability that at least one bidder has such a type; necessity is immediate and sufficiency is Border's theorem.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Border, Implementation of Reduced Form Auctions: A Geometric Approach, Econometrica 59 (1991)](https://doi.org/10.2307/2938181)
