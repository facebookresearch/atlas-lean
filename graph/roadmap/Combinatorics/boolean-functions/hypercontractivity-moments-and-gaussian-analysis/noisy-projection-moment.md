# Fourth moment of a predictor truncated to low-order parities

On the uniform $n$-bit cube, take any real response $f$ and any collection of parities
using at most $k$ bits each. Let $g$ retain exactly those terms in the Fourier expansion
of $f$. For $0\lt r\le1$, let $T_r f$ be the expected response after independently flipping
each bit with probability $(1-r)/2$. Then $r^{4k}\mathbb E[g^4]$ is at most
$9^k\mathbb E[(T_r f)^4]$. The original response need not have degree at most $k$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Lemma 10.38, p. 300. The book takes all parities up to the cutoff; the extension to any chosen subcollection, in fourth-moment form, is proved here.
