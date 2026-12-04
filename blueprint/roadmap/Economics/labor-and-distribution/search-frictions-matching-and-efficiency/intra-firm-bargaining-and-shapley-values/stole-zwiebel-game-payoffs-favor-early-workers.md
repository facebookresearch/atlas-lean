
# Stole–Zwiebel game payoffs favor early workers

In [firm bargaining with several workers](firm-bargaining-with-several-workers.md), define $\tilde \pi_0 = F(0)$ and, for $j = 1, \dots, n$,

$$\tilde \pi_j = \tilde \pi_{j-1} + \frac{G_j}{2^j}, \qquad G_j = F(j) - \tilde \pi_{j-1} - j \underline w,$$

and let the $i$-th of $n$ workers receive $\tilde w_{n,i} = \underline w + G_n/2^i$. In the source, these are the subgame perfect equilibrium payoffs of the Stole–Zwiebel game in the limit $q \to 0$; that characterization is a planned statement of this card. Then:

1. the payoffs are efficient: $\tilde \pi_n + \sum_{i=1}^n \tilde w_{n,i} = F(n)$;
2. the $i$-th worker captures the share $2^{-i}$ of the gains $G_n$, and the firm captures $2^{-n}$;
3. if $n \ge 2$ and $G_n \ne 0$, the workers' payoffs are pairwise distinct, so they differ from the Shapley values of [the firm–worker game](shapley-values-of-the-firm-and-its-workers.md), which give every worker the same payoff;
4. for $n = 2$, if the gains of the Shapley recursion at $j = 2$ are positive, the firm's payoff $\tilde \pi_2$ is strictly below its Shapley value $\pi_2$.

## Depends on

- [Firm bargaining with several workers](firm-bargaining-with-several-workers.md)
- [Shapley values of the firm and its workers](shapley-values-of-the-firm-and-its-workers.md)

## Proof depends on

- [Shapley values of the firm and its workers](shapley-values-of-the-firm-and-its-workers.md): the recursion for $\pi_j$ and the equal worker values.

*Item 1.* $\sum_{i=1}^n \tilde w_{n,i} = n \underline w + G_n (1 - 2^{-n})$, and adding $\tilde \pi_n = \tilde \pi_{n-1} + G_n 2^{-n}$ gives $\tilde \pi_{n-1} + n \underline w + G_n = F(n)$.

*Item 2.* This is read off from the formulas.

*Item 3.* $G_n/2^i$ takes $n$ distinct values for $i = 1, \dots, n$ when $G_n \ne 0$.

*Item 4.* $\tilde \pi_1 = \pi_1 = F(0) + (F(1) - F(0) - \underline w)/2$. Hence $G_2$ equals the Shapley gains $F(2) - \pi_1 - 2\underline w > 0$, and $\tilde \pi_2 = \pi_1 + G_2/4 < \pi_1 + G_2/3 = \pi_2$.

## Sources
- B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values", *Review of Economic Studies* 86(2):564–592, 2019, <https://doi.org/10.1093/restud/rdy015> (version read: the published article in the VU Research Portal, <https://research.vu.nl/ws/files/104850265/Intra_Firm_Bargaining_and_Shapley_Values.pdf>): Section 2.2, Theorem 1 with (14) and (15) (p. 574), and Section 2.3 (p. 575) on the comparison with the Shapley values. The source states that the firm's payoff differs from its Shapley value for every $n \ge 2$; this page proves the worker comparison for all $n \ge 2$ and the firm comparison for $n = 2$.
