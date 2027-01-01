# 0 mod p fingerprint selection at the density of winnowing

Let $w \ge 1$ and $d = 2/(w + 1)$, the density of winnowing. In the 0 mod $p$ method each hash of the
[sequence of $k$-gram hashes](kgram-hashes.md) is selected as a fingerprint when it is divisible by $p$; at the density of
winnowing $p = 1/d = (w + 1)/2$. Model the selections as independent, each hash being selected with probability $d$ (for
an integer $p = (w + 1)/2$ and hashes independent and uniform on a range whose size is a multiple of $p$, this is the event
that the hash is divisible by $p$). Then the probability that a given [window](window.md) of $w$ consecutive hashes, which
covers a string of length $t = w + k - 1$, contains no selected hash is

$$(1 - d)^w = \Bigl(\frac{w - 1}{w + 1}\Bigr)^{w}.$$

## Depends on

- [Kgram Hashes](kgram-hashes.md)
- [Window](window.md)

## Remarks

The source's claims beyond the statement above. For large $w$ the probability is about
$e^{-2w/(w + 1)} = e^{-2 + 2/(w + 1)}$, that is, about $13.5\%$ (Sec. 3.1.1, p. 80). The authors warn that the events for two
overlapping strings are not independent, and that the probability is therefore not a good estimate for the fraction of all
such substrings of a text without a selected fingerprint (Sec. 3.1.1, p. 80). In the model above, for a text with at least
one full window, the expected fraction of windows without a selected hash is still $(1 - d)^w$, by linearity of expectation.
Windows that share no hash position are independent, even if their strings overlap. For $w \ge 2$ two windows at a shift
$1 \le j < w$ have covariance $(1 - d)^{w + j} - (1 - d)^{2w} > 0$, so in a text with at least two windows the fraction has a
larger variance than for independent events.

For $w \ge 2$ the method has no match-length guarantee: for every $L$, a run of $L$ consecutive hashes contains no selected
one with probability $(1 - d)^L > 0$. For $w = 1$ the density is $1$, every hash is selected, and no match is missed.

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Sec. 3.1.1 (comparison to 0 mod $p$ at the same density), p. 80.
