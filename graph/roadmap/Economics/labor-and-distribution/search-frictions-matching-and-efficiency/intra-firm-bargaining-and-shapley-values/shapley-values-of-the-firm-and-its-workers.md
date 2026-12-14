
# Shapley values of the firm and its workers

In the firm–worker game of [firm bargaining with several workers](firm-bargaining-with-several-workers.md), the Shapley value $\pi_n$ of the firm satisfies

$$\pi_0 = F(0), \qquad \pi_j = \pi_{j-1} + \frac{F(j) - \pi_{j-1} - j \underline w}{1 + j} \quad (j = 1, \dots, n),$$

and the Shapley value of each worker is

$$w_n = \underline w + \frac{F(n) - \pi_{n-1} - n \underline w}{1 + n}.$$

So the firm and each worker capture the same share $1/(1 + n)$ of the gains from trade $F(n) - \pi_{n-1} - n \underline w$.

## Depends on

- [Firm bargaining with several workers](firm-bargaining-with-several-workers.md)

## Proof depends on

The proof uses the permutation formula for the Shapley value; it cites no other theorem.

*The firm.* In a uniformly random order of the $n + 1$ players, the number $k$ of workers preceding the firm is uniform on $\{0, \dots, n\}$. The firm's marginal contribution is then $F(k) - k \underline w$. Hence $(n + 1)\, \pi_n = \sum_{k=0}^{n} (F(k) - k \underline w)$, and subtracting the same identity for $n - 1$ gives $(n + 1)\pi_n = n \pi_{n-1} + F(n) - n \underline w$, which is the recursion.

*The workers.* Workers are symmetric, and the values sum to $F(n)$, so $w_n = (F(n) - \pi_n)/n$. By the recursion,

$$F(n) - \pi_n = \frac{n}{n + 1} \bigl(F(n) - \pi_{n-1}\bigr) + \frac{n \underline w}{n + 1},$$

so $w_n = (F(n) - \pi_{n-1} + \underline w)/(n + 1)$, which equals the stated formula.

## Sources
- B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values", *Review of Economic Studies* 86(2):564–592, 2019, <https://doi.org/10.1093/restud/rdy015> (version read: the published article in the VU Research Portal, <https://research.vu.nl/ws/files/104850265/Intra_Firm_Bargaining_and_Shapley_Values.pdf>): Section 2.3, equations (16) and (17) (p. 575), which the source attributes to Stole and Zwiebel (1996a, Theorem 4). The derivation is written out on this page.
