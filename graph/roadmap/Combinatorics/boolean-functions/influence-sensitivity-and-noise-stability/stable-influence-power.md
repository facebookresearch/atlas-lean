# A coordinate's stable influence is bounded by a power of its flip probability

Let $f$ take signs on the uniform $n$-bit cube, let $i$ be a coordinate and let
$0\le r\le1$. The $r$-stable influence of $i$, obtained by summing squared Fourier
coefficients containing $i$ with weight $r^{\max\{|S|-1,0\}}$, is at most its ordinary
influence raised to $2/(1+r)$. Ordinary influence is the probability that flipping $i$
changes the output. At $r=0$ only the singleton term remains, with $0^0=1$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Corollary 9.25, p. 264; Definition 2.52, p. 57.
