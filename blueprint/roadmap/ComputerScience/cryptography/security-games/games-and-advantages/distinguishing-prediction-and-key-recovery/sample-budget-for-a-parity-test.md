# Sample budget for a signed parity test

This test distinguishes two known laws of a sign, given independent observations from one fixed law. The resource is the number of signs, not oracle calls or the cost of obtaining a sign.

Fix a real $0\lt c\le1$ and a positive integer $d$. In world zero the signs $Z_1,\ldots,Z_d\in\{-1,1\}$ are independent with mean zero. In world one they are independent with mean $c$. These means specify the sign laws. The test, knowing $c$, reads the $d$ signs and returns one if and only if $\sum_i Z_i> dc/2$ (a tie returns zero). With $P_j$ denoting the law in world $j$,

$$
P_0[\mathrm{test}=1]\le 4/(dc^2),\qquad P_1[\mathrm{test}=0]\le 4/(dc^2).
$$

For $d\ge 32/c^2$ the signed acceptance gap $P_1[\mathrm{test}=1]-P_0[\mathrm{test}=1]$ is at least $3/4$. The test needs no further observations. The threshold comparison is a mathematical decision rule; no cost for representing an arbitrary real $c$ is asserted. The specification gives no sample guarantee for correlated signs.

## Depends on

- [Distinguishing advantage](../advantage.md)

## Proof depends on

- [Distinguishing advantage](../advantage.md)
- [Variance of an independent sample mean](../../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md)
- [Chebyshev’s inequality](../../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Sources

- [MIT 6.041SC, Lecture 19, “Chebyshev’s inequality” and “Convergence of the sample mean”](https://ocw.mit.edu/courses/6-041sc-probabilistic-systems-analysis-and-applied-probability-fall-2013/d569abb143b22f469a09ff218cb3383c_MIT6_041SCF13_L19.pdf) (variance of a sample mean and its finite-sample deviation bound, applied in the two worlds at deviation $c/2$).
- [Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6](https://toc.cryptobook.us/book.pdf), Appendix B.1.2 for the distinction between a threshold test and its advantage; the bound here is the additive sign test, not Theorem B.3.
