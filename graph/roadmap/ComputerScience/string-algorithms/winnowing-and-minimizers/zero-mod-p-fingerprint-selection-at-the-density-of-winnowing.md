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

The source's claims beyond the statement above. Schleimer, Wilkerson and Aiken approximate this probability for large $w$ as
"$\approx e^{-2w/(w+1)} = e^{-2+2/(w+1)} \sim 13.5\%$", and note: "Please note that for two overlapping such strings these
events are not independent. Thus the probability we compute is not a good estimate for the fraction of all such substrings of a
text that do not have a fingerprint selected using the 0 mod $p$ algorithm" (Sec. 3.1.1, p. 80).

## Sources

- S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document fingerprinting", in *Proc. 2003 ACM SIGMOD International Conference on Management of Data*, 2003, 76–85, <https://doi.org/10.1145/872757.872770>, read in the authors' copy <https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf>: Sec. 3.1.1 (comparison to 0 mod $p$ at the same density), p. 80.
