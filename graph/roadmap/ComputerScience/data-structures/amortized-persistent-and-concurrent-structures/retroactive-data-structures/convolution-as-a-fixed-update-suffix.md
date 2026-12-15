# Convolution as a fixed update suffix

A word-register history has named registers, initially zero. An update either assigns a specified word to a register or assigns the sum or product of two named registers to a register; a present query returns a named register's contents.

Fix $n\ge 2$, set $L=2^{\lceil\log_2(2n-1)\rceil}$, and let $p$ be a prime with $L\mid(p-1)$. In this instance, a word encodes a residue in $\{0,\ldots,p-1\}$, and the register operations are **exact** addition and multiplication modulo $p$, each counted as one update. Fix a primitive $L$th root $\omega\in\mathbb F_p$. There is a fixed sequence of $O(n\log n)$ updates on $O(n)$ registers that takes two length-$n$ vectors $u,v$ in designated input registers to their linear convolution in $2n-1$ designated output registers:

$$(u*v)_k=\sum_{i+j=k}u_i v_j,\qquad 0\le k\le 2n-2.$$

The schedule and its constants depend on $n,p,\omega$, not on the inputs. This is an exact finite-field instance of the fixed-suffix construction, not a claim about every word algebra or an unrestricted lower bound in this instance.

## Depends on

- Finite vectors of word registers, prime fields and the convolution of two finite vectors.

## Proof depends on

- [Ring operations of the radix-two FFT](../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/fast-fourier-transform/ring-operations-of-the-radix-two-fft-executor/fft-r.md)
- [Ring-operation bound for the radix-two FFT](../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/fast-fourier-transform/ring-operations-of-the-radix-two-fft-executor/fft-r-time-le.md)
- Root-of-unity orthogonality and inversion of a Fourier transform over a field containing the root.

## Proof sketch

The root $\omega$ has order $L$, so the sum of the powers of $\omega^j$ over one period vanishes for $j$ not divisible by $L$ and equals $L$ otherwise. Since $p\nmid L$, the inverse of the forward transform with $\omega$ is the transform with $\omega^{-1}$ followed by multiplication by $L^{-1}$ in $\mathbb F_p$. Both directions can use a radix-two FFT: the even and odd transforms use the squared root, and the butterflies use additions, subtractions and multiplications. Subtraction is addition after multiplication by the constant $-1$. Each butterfly can therefore be expressed using a bounded number of legal register updates; all its addresses and twiddle constants can be fixed in advance. In-place butterflies, temporary words and the fixed permutations use only $O(L)$ registers. The work in each of $\log_2 L$ stages is $O(L)$ updates.

Zero-pad both inputs to length $L$, transform them, multiply their transformed coordinates pointwise and apply the inverse transform. Orthogonality gives cyclic convolution at length $L$. Since the product of the two input polynomials has degree at most $2n-2<L$, there is no wraparound in the output coefficients. The padding, pointwise products and final scaling take $O(L)$ updates, so total updates are $O(L\log L)=O(n\log n)$. This implementation requires a word representation large enough for the residues and the specified exact modular operations. Ordinary wraparound arithmetic modulo $2^w$ need not admit these transforms or the inverse normalization.

## Sources

- R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic*, Cambridge University Press, §§2.3.1–2.3.2, Equation (2.1) and Theorems 2.3.1–2.3.2 (principal roots, inversion, in-place forward and backward FFTs); [authors' version 0.5.1](https://arxiv.org/abs/1004.4710), pp. 55–59.
- [E. D. Demaine, J. Iacono and S. Langerman, “Retroactive data structures”](https://doi.org/10.1145/1240233.1240236), *ACM Transactions on Algorithms* 3(2), Article 13, 2007, §3.1, proof of Theorem 3 (using a fixed update suffix for convolution).
