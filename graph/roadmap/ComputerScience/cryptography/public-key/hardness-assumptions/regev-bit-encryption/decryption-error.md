# Decryption error from subset-noise tails

Consider Regev bit encryption with dimension $n\ge 1$, sample count $m\ge 1$, modulus $q\ge 2$, and error law $\chi$ on $\mathbb Z_q$. Write $h=\lfloor q/2\rfloor$ and $|x|_q=\min(t,q-t)$, where $t\in\{0,\ldots,q-1\}$ represents $x$. Let $\chi^{*k}$ denote the law of a sum modulo $q$ of $k$ independent samples from $\chi$, with $\chi^{*0}$ the point mass at zero.

Suppose $\delta>0$ and, for every $0\le k\le m$,

$$
\Pr_{E\sim\chi^{*k}}\bigl[|E|_q<h/2\bigr]>1-\delta.
$$

Then for **each** bit $\mu$, the probability of a decryption error is at most $\delta$, over fresh key generation and encryption of $\mu$.

## Proof sketch

Write $e_i$ for the public-key errors and $S$ for the subset of rows selected by the encryption coins. Regev’s cancellation gives the residual $\mu h+\sum_{i\in S} e_i$ modulo $q$. If the sum has circular distance strictly less than $h/2$ from zero, the residual is closer to $\mu h$ than to the other codeword. Conditional on $S$, the sum has law $\chi^{*|S|}$, so the hypothesis applies to every subset, including the empty one.

## Depends on

- [Regev’s subset-sum encryption scheme](scheme.md)
- [LWE error distribution](../lwe-errors.md)

## Proof depends on

- [Unique decoding below half the codeword separation](../../lattice-and-code-based-cryptography/regev-and-dual-regev-encryption/regev-single-bit-general-modulus-correctness.md)

## Sources

- O. Regev, [“On lattices, learning with errors, random linear codes, and cryptography”](https://arxiv.org/abs/2401.03703v1), *Journal of the ACM* 56(6), Article 34 (2009), §5, Lemma 5.1 and its proof.
