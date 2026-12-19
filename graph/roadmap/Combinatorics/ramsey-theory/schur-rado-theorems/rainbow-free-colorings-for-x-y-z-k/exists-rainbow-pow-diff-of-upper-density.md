# Upper density threshold for rainbow solutions of $x - y = z^k$

Let $k\ge2$ be an integer, $s=\lfloor k/2\rfloor$, and $\delta=(4^s-1)/(3\cdot 4^s)$. Color the positive integers with three colors. Suppose there is an $\varepsilon>0$ such that for arbitrarily large $N$, **every** color occurs more than $(\delta+\varepsilon)N$ times in the same prefix $\{1,\ldots,N\}$. Then some positive $x,y,z$ satisfy $x=y+z^k$ and have pairwise distinct colors.

## Remarks

The source's claims beyond the statement above. Lemma 6 uses the minimum of three counts on one prefix. The printed statement of Theorem 3 (p. 9) instead uses the separate upper density of each color class. That version is false as stated; see [`MetaMathlibExt.RainbowPowerDifferenceCounterexample.not_exists_rainbow_powDiff_of_upperDensity`](not-exists-rainbow-pow-diff-of-upper-den.md).

## Sources

- Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and Rainbow Numbers for $x-y=z^k$*, INTEGERS 24 (2024), A105, [Lemma 6, pp. 8–9, and the proof of Theorem 3, p. 9](https://math.colgate.edu/~integers/y105/y105.pdf#page=8). The hypothesis here is the common-prefix proportion form: it implies, but is not identical to, the count condition printed in Lemma 6.
