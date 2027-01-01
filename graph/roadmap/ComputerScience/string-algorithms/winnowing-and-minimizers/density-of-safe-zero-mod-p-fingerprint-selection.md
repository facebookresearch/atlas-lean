# Density of Safe 0 mod p fingerprint selection

Let $w \ge 1$ and $0 < P \le 1$. In the [sequence of $k$-gram hashes](kgram-hashes.md) of a document, call a hash *good* if it
is divisible by $p$, *bad* if neither it nor any of the $w - 1$ hashes to its left is good, and *ugly* otherwise. The Safe
0 mod $p$ method selects every hash that is not ugly. It is a [local algorithm](is-local.md) with guarantee
$t = w + k - 1$: every [window](window.md) of $w$ hashes contains a good hash or ends with a bad one. Model the good hashes as
independent, each hash being good with probability $P$ (for $P = 1/p$ and hashes independent and uniform on a range whose
size is a multiple of $p$, this is divisibility by $p$). Then every position with at least $w - 1$ positions to its left is
selected with probability

$$P + (1 - P)^w,$$

the sum of the probabilities $P$ that it is good and $(1 - P)^w$ that it is bad.

## Depends on

- [Kgram Hashes](kgram-hashes.md)
- [Window](window.md)
- [Local algorithm](is-local.md)

## Remarks

The source's claims beyond the statement above. Schleimer, Wilkerson and Aiken compare this density with that of
winnowing. For small $P$ they replace $(1 - P)^w$ by $e^{-wP}$, minimize $P + e^{-wP}$ at $P = \ln w / w$, and conclude
from the minimum that the density of Safe 0 mod $p$ is at least $(1 + \ln w)/w$ (Sec. 3.1.2, p. 80). For $w \ge 2$ this is
the minimum of the exponential approximation, but not a lower bound for the exact density: for $w = 2$ and $P = 1/2$ the
exact density is $3/4$, less than $(1 + \ln 2)/2 \approx 0.85$.

The authors conclude that Safe 0 mod $p$ is considerably denser than [winnowing](density-of-winnowing.md) (Sec. 3.1.2,
p. 80). For the exact density the two agree at $w = 1$, where both are $1$, and Safe 0 mod $p$ is denser for every $w \ge 2$
and $0 < P \le 1$: the minimum of $P + (1 - P)^w$ is $1 - \frac{w - 1}{w}\,w^{-1/(w - 1)}$, attained at
$P = 1 - w^{-1/(w - 1)}$, and it is larger than $2/(w + 1)$ because $(1 + 1/w)^{w - 1} < w$.

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Sec. 3.1.2 (comparison to 0 mod $p$ with guarantee), p. 80.
