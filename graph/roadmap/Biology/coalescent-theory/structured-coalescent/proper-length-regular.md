# Proper Length regular

For `0 < m < n`, each proper run length agrees almost everywhere with a measurable
function. The total length of the size class is finite almost surely. These are regularity
properties of the lengths in §1.3, not assertions about the finiteness of their means.

Start the $n$ independent standard Brownian drivers at grid positions $1/n,\ldots,n/n$, projecting modulo one on the circle. Independence is of the driving paths, not merely a statement about each marginal. If two labels instead use the same displacement path and start half a unit apart on the line, their separation remains constant and the singleton occupation time is infinite. For a proper run of $m$ labels, the length is the elapsed time during which that run is an entire block of equal positions. The assertion covers both the real line and the unit circle, including runs that wrap around the last label on the circle. On the line an overhanging run is empty and has length zero.

A first contact by time $T$ can be detected on the compact interval $[0,T]$; it need not occur at a rational time. Almost surely every free path meets the lowest-label free path, since the difference of two independent real Brownian motions is a rescaled Brownian motion. The same meeting of real lifts also gives a meeting after projection to the circle. The priority rule may attach a particle to a different, earlier path first. Induction over the labels then gives a finite time after which all positions agree. No proper run can be a whole block beyond that time. This proves almost-sure finiteness, not finite expectation.

## Sources

- Y. Shuai, *The site frequency spectrum for coalescing Brownian motion*, [arXiv:2308.07533v1](https://arxiv.org/pdf/2308.07533v1), §§1.2–1.3, pp. 2–4, equations (1)–(4) and the discussion after Proposition 1.1.
