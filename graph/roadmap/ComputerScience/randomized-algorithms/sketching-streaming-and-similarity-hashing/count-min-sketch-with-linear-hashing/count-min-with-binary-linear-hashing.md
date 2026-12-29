# Count-Min sketch with binary linear hashing

Let each row of a Count-Min sketch use a hash $h_A(x) = A x$ over $\mathbb{F}_2$ from $n$-bit items to $m$-bit bucket indices ($2^m$ buckets), with $A$ a uniformly random $m \times n$ binary matrix, independently for each of $d\ge 1$ rows. A seed is a tuple of $d$ matrices, so there are $2^{mnd}$ seeds. This family is universal. For a weighted insertion-only stream and a query item $x$, both fixed before the seeds are drawn, the estimate never underestimates the frequency $f_x$, and for every $\varepsilon > 0$

$$
\Pr\left[\hat f_x > f_x + \varepsilon \|f\|_1\right] \le \left(\frac{1}{2^m \varepsilon}\right)^d ,
$$

so $2 \le 2^m \varepsilon$ gives failure probability at most $2^{-d}$. Tables built with the same hashes merge by entrywise addition, and every counter is at most the total stream weight.

## Proof sketch

For $x \ne y$, $Ax = Ay$ iff $A(x - y) = 0$, which happens with probability $2^{-m}$ since $A(x-y)$ is uniform. The expected collision noise in one row is at most $\|f\|_1 / 2^m$; Markov's inequality bounds one row's failure by $1/(2^m\varepsilon)$, and independent rows multiply.

## Depends on

- [Weighted Freq](../streaming-and-memory-hierarchy-models/weighted-freq.md)
- [Counter](../../../data-structures/hashing/count-min-sketch-deterministic-guarantees/counter.md)
- [Seeded Estimate](../streaming-and-memory-hierarchy-models/seeded-estimate.md)
- [Indexed universal hash family](../../../data-structures/hashing/universal-hashing/is-universal-on.md)
- [Bits](../../../../TheoryOfComputation/counting-complexity/counting-and-the-polynomial-hierarchy/bits.md)

## Proof depends on

- [The Count-Min sketch](../streaming-and-memory-hierarchy-models/the-count-min-sketch.md)
- [Pairwise-independent hashing by affine maps over GF(2)](../../../../TheoryOfComputation/counting-complexity/counting-and-the-polynomial-hierarchy/pairwise-independent-hashing-by-affine-maps.md)

## Sources

- G. Cormode and S. Muthukrishnan, "An Improved Data Stream Summary: The Count-Min Sketch and Its Applications", *Journal of Algorithms* 55(1):58–75, 2005, authors' copy <https://www.cs.ox.ac.uk/people/graham.cormode/pubs/papers/cm-full.pdf>, in its printed pagination: the sketch structure and its update in Section 3 (pp. 5–6), the minimum estimate in Section 4.1 (p. 6), and Theorem 1, its proof and the remark on an alternative width (p. 7). The source gives the standard Count-Min argument, not a theorem about this binary-linear implementation.
