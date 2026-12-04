# A finite identity splitting with controlled head and tail

For every finite-dimensional real or complex normed space $N$ and $\delta>0$, there is a positive finite list $(B_j)_{j=1}^p$ of rank-at-most-one operators summing to $I_N$. For each prefix $1\le k\le p$, its head $H_k=\sum_{j\le k}B_j$ and tail $Q_k=\sum_{j>k}B_j$ satisfy $\|H_k\|+\|Q_k\|\le1+\delta$.

## Proof sketch

For $d=\dim N>0$, the cyclic formulas give $\|H_k\|+\|Q_k\|\le1+(d-1)/m$. Choose $m$ with $(d-1)/m<\delta$. For $N=0$, use a single zero map; its identity is zero. This explicit zero extension uses rank at most one.

## Depends on

- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [Head and tail formulas for the cyclic splitting](cyclic-head-tail-formulas.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Lemma 1.4 pp. 3–4, with explicit zero-dimensional extension.
