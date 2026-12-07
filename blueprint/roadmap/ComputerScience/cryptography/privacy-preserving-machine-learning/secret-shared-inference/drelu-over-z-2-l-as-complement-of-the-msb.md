# DReLU over Z_{2^l} as complement of the MSB

This page concerns the sign test $\mathrm{DReLU}$ over the ring $\mathbb{Z}_L$, $L=2^\ell$, of $\ell$-bit integers, where values are encoded in two's complement. It asks how the sign test relates to the bits of the representation.

Let $\ell\ge1$ and $L=2^\ell$. The lift of $a\in\mathbb{Z}_L$ is its representative $a_u\in\{0,1,\dots,L-1\}$, written in binary with $\ell$ bits, bit $0$ to bit $\ell-1$. In two's complement, $a$ encodes the integer $a_u$ if $a_u<2^{\ell-1}$ and $a_u-L$ otherwise. $\mathrm{DReLU}(a)=1$ when this integer is at least $0$, and $\mathrm{DReLU}(a)=0$ otherwise. The top bit $\mathrm{MSB}(a)$ of $a$ is bit $\ell-1$ of $a_u$, the most significant bit. The complement of a bit $b$ is $1\oplus b$, with $\oplus$ the exclusive or of bits.

**Theorem.** In two's complement at width $\ell\ge1$, $\mathrm{DReLU}$ is the complement of the top bit, bit $\ell-1$, of the representation, that is, $\mathrm{DReLU}(a)=1\oplus\mathrm{MSB}(a)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, Rahul Sharma, "CrypTFlow2: Practical 2-Party Secure Inference", ACM CCS 2020, DOI 10.1145/3372297.3417274; numbers and equations from the author-deposited arXiv:2010.06457v1: §3.2 (Protocol for DReLU for $\ell$-bit integers), and §1.2 (Our Techniques, DReLU).
