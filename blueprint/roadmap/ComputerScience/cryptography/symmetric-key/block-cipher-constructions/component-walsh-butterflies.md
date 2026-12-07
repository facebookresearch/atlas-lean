# Butterfly algorithm for one component Walsh column

Input is a complete $n$-bit to $m$-bit lookup table and one output mask; output is a signed integer array, not a table of probabilities. The input and output indices use the same coordinate order.

Let $n,m\ge1$, $V_j=\mathbb F_2^j$, $N=2^n$, $s:V_n\to V_m$, and $v\in V_m$. Identify array index $i$ with the bits of $i$, coordinate $k$ having weight $2^k$. Start with $A_0[i]=(-1)^{v\cdot s(i)}\in\mathbb Z$. At stage $k=0,\ldots,n-1$ put $h=2^k$. For each block start $b=0,2h,4h,\ldots,N-2h$ and offset $0\le j\lt h$, read $P=A_k[b+j]$, $Q=A_k[b+j+h]$ **before** writing either result:

$$
A_{k+1}[b+j]=P+Q,\qquad A_{k+1}[b+j+h]=P-Q.
$$

Return $A_n$ in natural index order. Operations are exact integer arithmetic; there is no division, absolute value, bit reversal, or modular reduction. A zero output mask is legal. For $n=m=1$, $s$ the identity and $v=1$, the initial pair $(1,-1)$ becomes $(0,2)$.

## Depends on

- [Parity](../piling-up-lemma-and-toy-substitution-permutation/parity.md)

## Proof depends on

None.

## Sources

- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §2.3, algorithm “Fast Fourier-Hadamard transform” and Figure 2.1 (butterfly stages and coordinate order), applied to a component sign.
