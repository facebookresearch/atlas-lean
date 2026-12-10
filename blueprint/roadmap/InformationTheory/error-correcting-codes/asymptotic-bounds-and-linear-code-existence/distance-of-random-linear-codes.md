# Random linear codes have distance near the Gilbert-Varshamov bound with high probability

Let $H_2(\delta) = -\delta\log_2\delta - (1-\delta)\log_2(1-\delta)$ be the binary entropy in bits. Let $k, n, d, t \in \mathbb{N}$ with $2d \le n$ and $k + t \le n\,(1 - H_2(d/n))$. The page assumes $d \ge 1$. If $G$ is a uniformly random $k \times n$ matrix over $\mathbb{F}_2$, then with probability greater than $1 - 2^{-t}$ the linear code $\{x G : x \in \mathbb{F}_2^k\}$ has every two distinct messages encoded at Hamming distance at least $d$ (in particular $G$ has full rank $k$ and the code has minimum distance at least $d$).

## Proof sketch

For a fixed nonzero $x$, the map $G \mapsto xG$ is additive and onto, so $xG$ is uniform on $\mathbb{F}_2^n$. Hence it has weight below $d$ with probability at most $\mathrm{Vol}_2(n, d-1)/2^n \le 2^{-n(1 - H_2(d/n))}$ by the entropy bound on the ball volume. A union bound over the $2^k - 1$ nonzero messages gives failure probability below $2^{k - n(1 - H_2(d/n))} \le 2^{-t}$.

## Depends on

- [Linear code](../linear-codes/linear-code.md)
- [Minimum distance](../linear-codes/min-dist.md)

## Proof depends on

- [Volume of a Hamming ball, entropy upper bound](../bounds-on-code-size/sum-choose-mul-pow-le-exp.md)
- [Gilbert–Varshamov bound for linear codes](../bounds-on-code-size/exists-linear-code-finrank-eq.md)

## Remarks

**The source's version.** Goldreich's Proposition E.1, "on the distance of random linear codes", opens Section E.1.2, "A Few Popular Codes"; in the author's draft of the appendix it begins: "Let $n, d, t : \mathbb{N} \to \mathbb{N}$ be such that, for all sufficiently large $k$, it holds that $n(k) \ge \max\bigl(2d(k), \frac{k + t(k)}{1 - H_2(d(k)/n(k))}\bigr)$ …" (Eq. (E.1)). The source states it asymptotically, for functions $n$, $d$ and $t$ of $k$ and all sufficiently large $k$, and concludes that a random linear transformation is a code of distance $d(k)$; the statement above is for fixed $k$, $n$, $d$ and $t$, adds the parenthetical on full rank and minimum distance, and assumes $d \ge 1$.

## Sources

- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008, Appendix E, Section E.1.2, "A Few Popular Codes" (which begins on p. 547), Proposition E.1 and Eq. (E.1); read in the author's draft of the appendix, "Apdx+Refs", <https://www.wisdom.weizmann.ac.il/~oded/CC/r6.pdf>, draft p. 604.
