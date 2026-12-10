
# Stole–Zwiebel game payoffs favor early workers

In [firm bargaining with several workers](firm-bargaining-with-several-workers.md), define $\tilde \pi_0 = F(0)$ and, for $j = 1, \dots, n$,

$$\tilde \pi_j = \tilde \pi_{j-1} + \frac{G_j}{2^j}, \qquad G_j = F(j) - \tilde \pi_{j-1} - j \underline w,$$

and let the $i$-th of $n$ workers receive $\tilde w_{n,i} = \underline w + G_n/2^i$. In the source, these are the subgame perfect equilibrium payoffs of the Stole–Zwiebel game in the limit $q \to 0$; that characterization is a planned statement of this card. Then:

1. the payoffs are efficient: $\tilde \pi_n + \sum_{i=1}^n \tilde w_{n,i} = F(n)$;
2. the $i$-th worker captures the share $2^{-i}$ of the gains $G_n$, and the firm captures $2^{-n}$;
3. if $n \ge 2$ and $G_n \ne 0$, the workers' payoffs are pairwise distinct, so they differ from the Shapley values of [the firm–worker game](shapley-values-of-the-firm-and-its-workers.md), which give every worker the same payoff;

## Depends on

- [Firm bargaining with several workers](firm-bargaining-with-several-workers.md)
- [Shapley values of the firm and its workers](shapley-values-of-the-firm-and-its-workers.md)

## Proof depends on

None: the efficiency, the shares and the comparison follow from the payoff formulas (the source's proof of Theorem 1, Appendix A, and its Section 2.3).

## Sources
- B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values", *Review of Economic Studies* 86(2):564–592, 2019, <https://doi.org/10.1093/restud/rdy015> (version read: the published article in the VU Research Portal, <https://research.vu.nl/ws/files/104850265/Intra_Firm_Bargaining_and_Shapley_Values.pdf>): Section 2.2, Theorem 1 with (14) and (15) (p. 574), and Section 2.3 (p. 575) on the comparison with the Shapley values. The source states that the firm's payoff differs from its Shapley value for every $n \ge 2$; this page states the worker comparison for all $n \ge 2$.
