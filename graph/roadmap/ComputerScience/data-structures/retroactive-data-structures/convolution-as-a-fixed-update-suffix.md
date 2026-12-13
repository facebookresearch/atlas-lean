# Convolution as a fixed update suffix

A word-register history has named registers, initially zero. An update either assigns a specified word to a register or assigns the sum or product of two named registers to a register; a present query returns a named register's contents.

Fix $n\ge 2$, set $L=2^{\lceil\log_2(2n-1)\rceil}$, and let $p$ be a prime with $L\mid(p-1)$. In this instance, a word encodes a residue in $\{0,\ldots,p-1\}$, and the register operations are **exact** addition and multiplication modulo $p$, each counted as one update. Fix a primitive $L$th root $\omega\in\mathbb F_p$. There is a fixed sequence of at most $Cn(1+\lfloor\log_2 n\rfloor)$ updates on at most $Cn$ registers, for one constant $C>0$ independent of $n$, $p$ and $\omega$, that takes two length-$n$ vectors $u,v$ in designated input registers to their linear convolution in $2n-1$ designated output registers:

$$(u*v)_k=\sum_{i+j=k}u_i v_j,\qquad 0\le k\le 2n-2.$$

The addresses and the specified words of the schedule depend on $n$, $p$ and $\omega$, but not on the inputs.

## Expansion

Proof prerequisites:

- [Ring operations of the radix-two FFT](../../algebraic-and-numerical-algorithms/fast-fourier-transform/ring-operations-of-the-radix-two-fft-executor/fft-r.md)
- [Ring-operation bound for the radix-two FFT](../../algebraic-and-numerical-algorithms/fast-fourier-transform/ring-operations-of-the-radix-two-fft-executor/fft-r-time-le.md)

## Sources

- R. P. Brent and P. Zimmermann, *Modern Computer Arithmetic*, Cambridge University Press, §§2.3.1–2.3.2, Equation (2.1) and Theorems 2.3.1–2.3.2 (principal roots, inversion, in-place forward and backward FFTs); [authors' version 0.5.1](https://arxiv.org/abs/1004.4710), pp. 55–59.
- [E. D. Demaine, J. Iacono and S. Langerman, “Retroactive data structures”](https://doi.org/10.1145/1240233.1240236), *ACM Transactions on Algorithms* 3(2), Article 13, 2007, §3.1, proof of Theorem 3 (using a fixed update suffix for convolution).
