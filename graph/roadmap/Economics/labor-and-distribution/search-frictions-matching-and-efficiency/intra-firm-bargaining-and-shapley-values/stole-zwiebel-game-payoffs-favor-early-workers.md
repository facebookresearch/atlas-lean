
# Stole–Zwiebel game payoffs favor early workers

In [firm bargaining with several workers](firm-bargaining-with-several-workers.md) (with $n \ge 1$ workers, output $F$ positive, strictly increasing and strictly concave on $\{0, 1, \dots, n\}$, and outside wage $\underline w \ge 0$), define $\tilde \pi_0 = F(0)$ and, for $j = 1, \dots, n$,

$$\tilde \pi_j = \tilde \pi_{j-1} + \frac{G_j}{2^j}, \qquad G_j = F(j) - \tilde \pi_{j-1} - j \underline w,$$

and let the $i$-th of the $n$ workers receive $\tilde w_{n,i} = \underline w + G_n/2^i$. Then:

1. the payoffs are efficient: $\tilde \pi_n + \sum_{i=1}^n \tilde w_{n,i} = F(n)$;
2. the $i$-th worker captures the share $2^{-i}$ of the gains $G_n$, and the firm captures the share $2^{-n}$: $\tilde \pi_n = \tilde \pi_{n-1} + G_n/2^n$;
3. if $n \ge 2$ and $G_n \ne 0$, the workers' payoffs $\tilde w_{n,1}, \dots, \tilde w_{n,n}$ are pairwise distinct, and some worker's payoff differs from that worker's [Shapley value](shapley-values-of-the-firm-and-its-workers.md) in the firm–worker game;
4. if $n \ge 2$ and $F(n) - F(n-1) > \underline w$, the firm's payoff $\tilde \pi_n$ is less than its [Shapley value](../../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md) in the firm–worker game.

## Sources
- B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values", *Review of Economic Studies* 86(2):564–592, 2019, <https://doi.org/10.1093/restud/rdy015> (locators follow the published article, copy in the VU Research Portal, <https://research.vu.nl/ws/files/104850265/Intra_Firm_Bargaining_and_Shapley_Values.pdf>): Section 2.2, Theorem 1 with (14) and (15) (p. 574), and Section 2.3 (p. 575) on the comparison with the Shapley values. Section 2.3 compares the payoffs for every $n \ge 2$, without the hypotheses $G_n \ne 0$ in item 3 and $F(n) - F(n-1) > \underline w$ in item 4.
