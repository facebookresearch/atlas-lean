# Manzini's empirical-entropy analysis of the Burrows-Wheeler transform

Compressing the Burrows–Wheeler transform of a string by move-to-front and order-zero arithmetic coding uses at most 8 n H_k + O(n) bits plus a term depending only on k and the alphabet, simultaneously for every k and every input string of length n.

Let $s$ be a string of length $n$ over an alphabet of size $h\ge2$, and for $k\ge0$ let $H_k(s)$ be its $k$-th order empirical entropy in bits, the average over length-$k$ contexts $w$ of the base-two zeroth-order empirical entropy of the symbols following $w$, weighted by context frequency. Following Sections 3 and 4 of the source, $\mathrm{BW0}(s)=\mathrm{Order0}(\mathrm{mtf}(\mathrm{bwt}(s)))$: $\mathrm{bwt}$ appends a unique end symbol $\#$, sorts the rotations of $s\#$ by their right-to-left contexts and removes $\#$ from the resulting first column, giving a string of length $n$; $\mathrm{mtf}$ is move-to-front whose initial list consists of the symbols in order of their first occurrence in its input; and $\mathrm{Order0}$ is an order-zero coder satisfying $\lvert\mathrm{Order0}(u)\rvert\le\lvert u\rvert H_0(u)+\mu\lvert u\rvert$ for every string $u$ (Eq. (11) of the source). The row index locating the original string is stored separately and is not counted.

**Theorem (Manzini, 2001).** Under the hypotheses above (Theorem 4.2 of the source), for every $k\ge0$ and every string $s$,

$$
\lvert\mathrm{BW0}(s)\rvert\ \le\ 8\,n\,H_k(s)+\Big(\mu+\frac{2}{25}\Big)n+h^k\big(2h\log_2h+9\big).
$$

The term $(\mu+\tfrac{2}{25})n$ is linear in $n$ and dominates when $H_k(s)$ is small, and the last term depends only on $k$ and $h$; the bound is meaningful for fixed $k$ and $h$ as $n$ grows. The proof uses that the transform groups the symbols following each length-$k$ context into contiguous blocks.

## Depends on

- [Burrows–Wheeler transform](../../../../ComputerScience/string-algorithms/burrows-wheeler-transform-and-fm-index/bwt.md)

## Proof depends on

- [Burrows–Wheeler transform](../../../../ComputerScience/string-algorithms/burrows-wheeler-transform-and-fm-index/bwt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Burrows-Wheeler transform with an end symbol, right-to-left contexts and k-th order empirical entropy in bits.
2. BWT groups characters by length-k contexts; move-to-front followed by an order-zero coder satisfying Eq. (11).
3. The bound 8 n H_k + (mu + 2/25) n + h^k(2h log2 h + 9) of Theorem 4.2 for every k.

## Sources

- [G. Manzini, *An analysis of the Burrows—Wheeler transform*, Journal of the ACM (2001)](https://doi.org/10.1145/382780.382782)
