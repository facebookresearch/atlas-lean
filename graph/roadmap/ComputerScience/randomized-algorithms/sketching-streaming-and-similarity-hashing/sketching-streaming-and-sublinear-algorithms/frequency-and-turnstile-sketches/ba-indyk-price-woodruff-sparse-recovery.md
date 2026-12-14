# Ba–Indyk–Price–Woodruff: lower bound for sparse recovery

Ba, Indyk, Price and Woodruff proved that any randomized linear sketch that recovers, for each fixed vector in $\mathbb{R}^n$, a $k$-sparse approximation with the $\ell_1/\ell_1$ guarantee for a constant factor $C$ needs $\Omega(k\log(n/k))$ measurements, matching known constructions for $2k\le n$.

**Theorem (Ba, Indyk, Price and Woodruff, 2010).** Let $1 \le k \lt n$ and let $C \ge 1$ be a constant. Suppose a probability distribution over matrices $A \in \mathbb{R}^{m \times n}$ and a recovery algorithm $\mathcal{R}$ satisfy: for every fixed $x \in \mathbb{R}^n$, with probability at least $3/4$ over the choice of $A$, the output $\hat x = \mathcal{R}(A, Ax)$ satisfies

$$
\|x - \hat x\|_1 \le C \min_{x' \in \mathbb{R}^n,\ |\mathrm{supp}(x')| \le k} \|x - x'\|_1 .
$$

Then $m \ge c_C\, k \log(n/k)$, where $c_C \gt 0$ depends only on $C$. In the range $2k\le n$, for deterministic schemes (a fixed $A$ for which the guarantee holds for every $x$), the source proves the explicit bound $m \ge \frac{1 - H_{\lfloor n/k \rfloor}(1/2)}{\log(4 + 2C)}\, k \log \lfloor n/k \rfloor$, where $H_q$ is the $q$-ary entropy function. In this same range, random Gaussian matrices and random sparse binary matrices achieve the $\ell_1/\ell_1$ guarantee with $m = O(k \log(n/k))$, so the bound is tight.

## Expansion

Deterministic case ($2k\le n$, so the entropy base is at least two): take a maximal set $Y$ of $k$-sparse vectors in $\{0, 1\}^n$ with pairwise Hamming distance at least $k$; by the Gilbert–Varshamov bound $\log |Y| \gt (1 - H_{\lfloor n/k \rfloor}(1/2))\, k \log \lfloor n/k \rfloor$. If $m$ were smaller than $\log|Y| / \log(4 + 2C)$, a volume argument would give $y \ne y'$ in $Y$ and noise vectors $z, z'$ in an $\ell_1$ ball of radius $k/(3 + 2C)$ with $A(y + z) = A(y' + z')$, and the recovery guarantee would force $\|y - y'\|_1 \lt k$, a contradiction.

Randomized case (Theorem 5.2 of the source): the proof reduces the one-way communication problem Augmented Indexing to sparse recovery. Alice holds a bit string encoding a sum of scaled codewords of a large code of $k$-sparse vectors, sends the rounded sketch $Ax$ (assuming without loss of generality that $A$ has orthonormal rows, and handling precision by adding a small random perturbation), and Bob, who knows the higher-order part of the string, subtracts it and uses the recovery guarantee to decode the codeword at his level, hence the bit he wants. With strings of length $d = \Omega(k \log(n/k) \log n)$ and messages of $O(m \log n)$ bits, the $\Omega(d)$ lower bound for Augmented Indexing gives $m = \Omega(k \log(n/k))$.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear sketches and the $\ell_1/\ell_1$ sparse recovery guarantee for each fixed signal.
- The Gilbert–Varshamov bound for codes of $k$-sparse binary vectors and the volume argument of the deterministic bound.
- The one-way communication lower bound for Augmented Indexing.
- The reduction from Augmented Indexing to randomized sparse recovery, including the orthonormalization of the rows of $A$ and the precision analysis.

## Depends on

- [Linear sketch](../optimal-distinct-elements-and-lp-sampling/linear-sketch.md)

## Proof depends on

- [Linear sketch](../optimal-distinct-elements-and-lp-sampling/linear-sketch.md)

## Sources

- K. Do Ba, P. Indyk, E. Price and D. P. Woodruff, “Lower Bounds for Sparse Recovery”, *Proceedings of the Twenty-First Annual ACM-SIAM Symposium on Discrete Algorithms* (2010), 1190–1197, [doi:10.1137/1.9781611973075.95](https://doi.org/10.1137/1.9781611973075.95) (Theorem 3.1 and Corollary 3.1: the deterministic bound; Theorem 5.2: the randomized bound via Augmented Indexing; numbering as in the full version, arXiv:1106.0365).
