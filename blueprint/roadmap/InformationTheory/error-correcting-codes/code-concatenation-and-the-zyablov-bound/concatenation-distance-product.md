# Product distance of concatenated linear codes

Let $q$ be a prime power and $k\ge 1$. Let $C_{\mathrm{out}}$ be a linear $[N,K,D]_{q^k}$ code and $C_{\mathrm{in}}$ a linear $[n,k,d]_q$ code, with positive minimum distances $D$ and $d$. Choose an $\mathbb F_q$-linear identification $\mathbb F_{q^k}\simeq\mathbb F_q^k$ and an injective linear encoder from $\mathbb F_q^k$ onto $C_{\mathrm{in}}$. In every word of $C_{\mathrm{out}}$, apply this encoder to each symbol through the chosen identification and concatenate the resulting $N$ blocks.

The image is an $\mathbb F_q$-linear code of length $Nn$ and dimension $Kk$. Its minimum Hamming distance is **at least** $Dd$. In particular its rate is $(K/N)(k/n)$ and its relative distance is at least $(D/N)(d/n)$.

## Depends on

- [Linear code](../linear-codes/linear-code.md)
- [Minimum distance](../linear-codes/min-dist.md)

## Proof depends on

- [Tower law for degrees of field extensions](../../../LinearAlgebra/bases-and-dimension/tower-law.md)

## Proof outline

The block encoder is an injective $\mathbb F_q$-linear map. Restriction of scalars multiplies the outer dimension by $k$. Two different outer words differ in at least $D$ coordinates; in each such coordinate, their encoded blocks differ in at least $d$ positions. Counting those positions in disjoint blocks gives the lower bound.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), August 26, 2025, Section 10.1, Theorem 10.1.1 and the paragraph after its proof, pp. 189–190.
