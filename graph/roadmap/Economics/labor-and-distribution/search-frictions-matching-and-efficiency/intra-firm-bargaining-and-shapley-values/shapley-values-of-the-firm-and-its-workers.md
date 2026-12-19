# Shapley values of the firm and its workers

In the firm–worker game, the firm's Shapley value solves a first-order difference equation in the number of workers, and the firm and each worker capture the same share $1/(1 + n)$ of the gains from trade.

**Theorem.** Let $n \ge 1$, let $F : \mathbb{N} \to \mathbb{R}$ be positive and strictly increasing on $\{0, 1, \dots, n\}$ and strictly concave there, in the sense that the marginal products $F(j + 1) - F(j)$ strictly decrease for $0 \le j < n$, and let $\underline w \ge 0$. Define $\pi_0 = F(0)$ and

$$\pi_j = \pi_{j-1} + \frac{F(j) - \pi_{j-1} - j \underline w}{1 + j} \quad (j \ge 1).$$

In the [firm–worker game](firm-bargaining-with-several-workers.md) with $n$ workers, production $F$ and outside wage $\underline w$, the [Shapley value](../../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md) of the firm is $\pi_n$, and the Shapley value of each worker is

$$w_n = \underline w + \frac{F(n) - \pi_{n-1} - n \underline w}{1 + n}.$$

So the firm and each worker capture the same share $1/(1 + n)$ of the gains from trade $F(n) - \pi_{n-1} - n \underline w$.

## Sources
- B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values", *Review of Economic Studies* 86(2):564–592, 2019, <https://doi.org/10.1093/restud/rdy015> (version read: the published article in the VU Research Portal, <https://research.vu.nl/ws/files/104850265/Intra_Firm_Bargaining_and_Shapley_Values.pdf>): Section 2.3, equations (16) and (17) (p. 575), which the source attributes to Stole and Zwiebel (1996a, Theorem 4).
