# An interval mistake guarantee without restarting expert weights

For $n>0$ binary experts with unit initial weights, process any finite prefix and continue
on any subsequent finite block. Vote by total weight with ties going to true. After each
outcome halve precisely those wrong weights at or above $W/(4n)$ for the old total $W$.
If the learner makes $M$ mistakes on the block and any fixed expert makes $m$, then
$M\ln(8/7)\le \ln(8n)+m\ln 2$. Hence the same inequality applies to the least mistake
count among experts on that block; the prefix length is unrestricted.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 18.4, p. 331, asks for an $O(m+\log n)$ bound on every contiguous block in its thresholded binary prediction game, with $m$ the best expert's block error count. The explicit constants, natural logarithms and per-expert finite inequality are proved here.
