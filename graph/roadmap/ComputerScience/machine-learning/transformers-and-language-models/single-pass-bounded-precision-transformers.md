# Single-pass transformers with bounded precision

Merrill and Sabharwal evaluate an encoder once, without feeding its output back as further input. Fix a finite alphabet $\Sigma$ and a depth $d$ independent of word length. At length $n$ let $p=p(n)$ be the precision budget, logarithmic in $n$ in their log-precision setting. For $w\in\Sigma^n$ start with $h_i^0=\varphi(w_i,i)$ for $1\le i\le n$, using a $p$-precision position embedding $\varphi:\Sigma\times\mathbb N\to\{0,1\}^p$ on the positions in range.

At one layer, write $h_i$ for the incoming $p$-bit values. Each of its $k$ parallel heads has a $p$-precision similarity $s_b:\{0,1\}^p\times\{0,1\}^p\to\{0,1\}^p$ for $1\le b\le k$. With $\bigoplus$ denoting the approximate sum of Appendix A, the head equations are

$$
Z_{ib}=\bigoplus_{j=1}^n s_b(h_i,h_j),\qquad
 a_{ib}=\bigoplus_{j=1}^n\left(\frac{s_b(h_i,h_j)}{Z_{ib}}\cdot h_j\right).
$$

The second formula applies only when the computed denominator $Z_{ib}$ is nonzero; the source gives no rule for $Z_{ib}=0$.

A shared $p$-precision map $f:(\{0,1\}^p)^{k+1}\to\{0,1\}^p$ returns $f(a_{i1},\ldots,a_{ik},h_i)$ at each position. The last argument gives access to the incoming value for a residual connection. Each layer has its own parameters. The result after all $d$ layers is the sequence $(h_i^d)_{i=1}^n$, not a sequence of newly generated tokens. For $n=0$ there are no positions to update.

## Expansion

- Give the iterated sum its own page with the signed mantissa and exponent, exact integer accumulation, truncation and overflow rule of Appendix A, Definitions 13–15.
- Separate the head computation in Definitions 7–8 from the layer and encoder in Definitions 9–12, specifying the arithmetic used for division and multiplication and what happens if $Z_{ib}=0$; Definition 8 gives no zero-denominator rule.
- Specify the binary readout for each recognition problem rather than assuming that Definition 12 selects a particular output bit.

## Depends on

- [Precision bounds for transformer operations](transformer-precision-bounds.md)
- [Space-bounded multi-tape machine](../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)

## Proof depends on

None.

## Sources

- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), §2, p. 534, for classification without feedback; §§4.1–4.5, Definitions 6–12, pp. 536–537, for the computation; Appendix A, Definitions 13–15, p. 544, for summation.
