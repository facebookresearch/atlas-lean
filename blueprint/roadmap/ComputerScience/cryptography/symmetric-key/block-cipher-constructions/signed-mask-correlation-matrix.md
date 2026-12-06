# Signed mask-correlation matrix of a binary map

A matrix entry measures parity agreement for a fixed pair of masks under uniform input. Index the matrix by the input mask first and the output mask second, and keep the sign.

For $n,m\ge1$ put $V_j=\mathbb F_2^j$. Let $S:V_n\to V_m$ be any deterministic map, $u\in V_n$, $v\in V_m$; write $u\cdot x$ for the coordinate dot product modulo two. Define an integer entry and its rational normalization by

$$
W_S(u,v)=\sum_{x\in V_n}(-1)^{u\cdot x+v\cdot S(x)},\qquad C_S(u,v)=\frac{W_S(u,v)}{2^n}.
$$

The exponent is the parity bit interpreted as 0 or 1. Both zero masks are allowed. Thus $C_S(u,v)$ is the normalized Fourier coefficient at the support of $u$ of the real sign function $x\mapsto(-1)^{v\cdot S(x)}$, with the rational result viewed in the reals. Equivalently, if $p$ is the probability that the parities agree under uniform input, the signed correlation is $2p-1$ and the signed bias is $p-1/2$. No output distribution or invertibility assumption is imposed.

## Depends on

- [Parity](../piling-up-lemma-and-toy-substitution-permutation/parity.md)
- [Fourier–Walsh coefficient under the uniform measure](../../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Proof depends on

None.

## Sources

- [Joan Daemen, René Govaerts and Joos Vandewalle, “Correlation Matrices”](https://doi.org/10.1007/3-540-60590-8_21), Definition 1 and §4 (signed correlation and the matrix, indexed output-mask first).
- [Joan Daemen, *Cipher and Hash Function Design*](https://cs.ru.nl/~joan/papers/JDA_Thesis_1995.pdf), §5.4.2 (open treatment of the matrix convention).
- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §2.3 (unnormalized transform) and §3.4 (components of an S-box).
