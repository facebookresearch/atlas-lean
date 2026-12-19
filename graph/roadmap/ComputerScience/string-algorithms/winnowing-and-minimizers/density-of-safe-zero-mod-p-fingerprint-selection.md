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

The source's claims beyond the statement above. Schleimer, Wilkerson and Aiken state that "this algorithm is local and is
therefore correct" (Sec. 3.1.2, p. 80). Approximating $(1 - P)^w \approx e^{-wP}$ "for small $P$", they minimize
$f(P) = P + e^{-wP}$ at $P_0 = \ln w / w$ and conclude that "the Safe 0 mod $p$ algorithm has density at least
$f(P_0) = (1 + \ln w)/w$, which is considerably more than that of winnowing: $2/(w + 1)$" (Sec. 3.1.2, p. 80).

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Sec. 3.1.2 (comparison to 0 mod $p$ with guarantee), p. 80.
