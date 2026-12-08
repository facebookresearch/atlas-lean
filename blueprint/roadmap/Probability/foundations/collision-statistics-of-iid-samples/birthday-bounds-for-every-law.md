# Birthday lower bounds for every sampling law

Let $\alpha$ be a finite set with $n$ elements, $\mu$ any distribution on $\alpha$, and $x_1, \dots, x_k$ i.i.d. from $\mu$. Then

$$
\Pr[\exists i<j:\ x_i = x_j] \ge 1 - e^{-k(k-1)/(2n)} \ge \min\Bigl(\frac{k(k-1)}{4n},\ 0.63\Bigr),
$$

and for the uniform law and $k < n/2$ the collision probability is also at most $1 - e^{-k(k-1)/n}$.

## Expansion

Proof prerequisites:

- [The uniform law minimizes the probability of a repeat among i.i.d. samples](uniform-law-minimizes-collisions.md)
- [Birthday lower bound, exponential form](../../../ComputerScience/cryptography/hash-functions/birthday-bound/one-sub-exp-le-collision-prob.md)

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", version 0.6, 2023, Appendix B, Theorem B.1 and Corollary B.2.
