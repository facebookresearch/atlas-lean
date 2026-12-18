# Tight Competitive Ratio of the Universal TSP in the Unit Square

Bertsimas and Grigni conjectured that every linear order on the unit square $[0,1]^2$ has order ratio at least of order $\log n$: for every order there exist $n$-point sets whose tour in that order is $\Omega(\log n)$ times longer than an optimal tour. Does this hold?

Let $M=[0,1]^2$ with the Euclidean distance $d$. For a linear order $\prec$ on $M$ and a finite set $S=\{s_1,\dots,s_n\}\subseteq M$ indexed so that $s_1\prec s_2\prec\dots\prec s_n$, the cost of visiting $S$ in the order $\prec$ and the optimal path length are

$$
\mathrm{cost}_\prec(S)=\sum_{i=1}^{n-1}d(s_i,s_{i+1}),\qquad \mathrm{tsp}(S)=\min_{\pi\in\mathrm{Sym}_n}\sum_{i=1}^{n-1}d(s_{\pi(i)},s_{\pi(i+1)}).
$$

The order ratio function of $\prec$ is

$$
\mathrm{OR}_\prec(n)=\sup\Big\{\frac{\mathrm{cost}_\prec(S)}{\mathrm{tsp}(S)}:\ S\subseteq M,\ 2\le|S|\le n,\ \mathrm{tsp}(S)>0\Big\}.
$$

Conjecture (Bertsimas and Grigni): for every linear order $\prec$ on $M$ there is $C_\prec>0$ with

$$
\mathrm{OR}_\prec(n)\ge C_\prec\log n\qquad\text{for all }n\ge2.
$$

The order is arbitrary: it need not be measurable or come from a space-filling curve. Since the Sierpiński-curve order of Platzman and Bartholdi has $\mathrm{OR}(n)=O(\log n)$, the conjecture says that $\Theta(\log n)$ is the optimal growth of the universal TSP ratio in the unit square.

## What would settle it

A proof that every linear order on $[0,1]^2$ admits, for every $n$, an $n$-point set with ratio $\Omega(\log n)$ would prove the conjecture. A linear order with $\mathrm{OR}_\prec(n)=o(\log n)$ along a sequence of $n$, or for all large $n$, would refute it.

## Status

As of 2026-12-12, Kravaris states the conjecture of Bertsimas and Grigni as open in the version cited; this page does not certify its present status. Platzman and Bartholdi prove $\mathrm{OR}(n)=O(\log n)$ for their Sierpiński-curve order, and Bertsimas and Grigni show that this order has ratio $\Omega(\log n)$. For arbitrary orders, Hajiaghayi, Kleinberg and Leighton prove $\mathrm{OR}_\prec(n)\ge C_\prec(\log n/\log\log n)^{1/6}$, and Kravaris improves this to $C_\prec(\log n/\log\log n)^{1/2}$ along arbitrarily large sets. Eades and Mestre prove the conjecture for hierarchical orders.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Kravaris, "Lower bounds for the universal TSP on the plane", Discrete & Computational Geometry (2026), [https://doi.org/10.1007/s00454-026-00850-w](https://doi.org/10.1007/s00454-026-00850-w); arXiv:2412.16448v1, [https://arxiv.org/abs/2412.16448v1](https://arxiv.org/abs/2412.16448v1), introduction (statement of Conjecture 1).
- D. Bertsimas and M. Grigni, "Worst-case examples for the spacefilling curve heuristic for the Euclidean traveling salesman problem", Operations Research Letters 8(5) (1989).
- L. K. Platzman and J. J. Bartholdi III, "Spacefilling curves and the planar travelling salesman problem", Journal of the ACM 36(4) (1989).
- M. T. Hajiaghayi, R. Kleinberg and T. Leighton, "Improved lower and upper bounds for universal TSP in planar metrics", Proceedings of the 17th ACM-SIAM Symposium on Discrete Algorithms (SODA 2006).
- P. Eades and J. Mestre, "An optimal lower bound for hierarchical universal solutions for TSP on the plane", COCOON 2020.
