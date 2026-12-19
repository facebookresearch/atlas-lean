# Multinomial resampling preserves weighted means in expectation

Let $x^1,\dots,x^N$ be points of a set $E$ (repetitions allowed), $N\ge1$, and let $w^1,\dots,w^N\ge0$ be weights with $\sum_kw^k>0$ and normalized weights $W^j=w^j/\sum_kw^k$. Multinomial resampling draws ancestor indices $A^1,\dots,A^N$ independently from $\{1,\dots,N\}$ with $\Pr(A^i=j)=W^j$ and sets $\hat X^i=x^{A^i}$; so each $\hat X^i$ has the law $\sum_jW^j\delta_{x^j}$. Then the numbers of copies $N^j=\#\{i:A^i=j\}$ have the multinomial distribution with $N$ trials and probabilities $W^1,\dots,W^N$, so that $\mathbb E\,N^j=NW^j$, and for every function $\varphi:E\to\mathbb R$

$$\mathbb E\Bigl[\frac1N\sum_{i=1}^N\varphi(\hat X^i)\Bigr]=\sum_{j=1}^NW^j\varphi(x^j).$$

## Depends on

- [Multinomial distribution](../../../../Probability/distributions/discrete/has-law-fin-histogram.md)

## Proof depends on

None.

## Sources

- P. Del Moral, A. Doucet and A. Jasra, *Sequential Monte Carlo samplers*, J. R. Stat. Soc. B 68(3) (2006), 411–436, <https://doi.org/10.1111/j.1467-9868.2006.00553.x>; published version read from the authors' copy <https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf>, Sec. 3.1: resampling copies particle $i$ $N_n^{(i)}$ times with $\sum_iN_n^{(i)}=N$ and expectation $NW_n^{(i)}$; sampling the $N$ new particles from the weighted distribution gives multinomially distributed $\{N_n^{(i)}\}$ with parameters $\{W_n^{(i)}\}$.
- C. A. Naesseth, F. Lindsten and T. B. Schön, *Elements of sequential Monte Carlo*, Foundations and Trends in Machine Learning 12(3) (2019), 187–306, <https://doi.org/10.1561/2200000074>; read in arXiv:1903.04797v3, numbering of v3, Sec. 2.2: resampling $N$ times independently, so that the number of times each particle is selected is multinomially distributed.
