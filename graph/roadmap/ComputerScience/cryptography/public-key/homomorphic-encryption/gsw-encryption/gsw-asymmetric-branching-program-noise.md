# Asymmetric noise growth for left-deep GSW homomorphic products

In GSW homomorphic encryption, multiplying a fresh ciphertext on the left into an accumulated ciphertext grows noise additively by $N B$ per step rather than multiplicatively, allowing polynomial-modulus evaluation of $\mathrm{NC}^1$ branching programs.

Let $(n, m, q, N)$ be GSW parameters with gadget matrix $G \in \mathbb{Z}_q^{(n+1) \times N}$ and bit-decomposition operator $G^{-1} : \mathbb{Z}_q^{(n+1) \times N} \to \{0, 1\}^{N \times N}$ satisfying $G \cdot G^{-1}(M) = M \bmod q$. For a secret key $s \in \mathbb{Z}_q^{n+1}$, say a GSW ciphertext $C \in \mathbb{Z}_q^{(n+1) \times N}$ encrypts a bit $\mu \in \{0, 1\}$ with noise bound $B$ if $C^{\mathsf T} s = \mu G^{\mathsf T} s + e \pmod q$ with $\|e\|_\infty \le B$. Define the asymmetric homomorphic product $C_1 \odot C_2 = C_1 \cdot G^{-1}(C_2)$.

**Theorem (Brakerski–Vaikuntanathan).** Let $C_1, \dots, C_L$ ($L \ge 1$) be GSW encryptions of bits $\mu_1, \dots, \mu_L \in \{0, 1\}$ each having noise bound at most $B$. Define the left-deep product chain $P_1 = C_1$ and $P_j = C_j \odot P_{j-1}$ for $2 \le j \le L$. Then $P_L$ encrypts the product $\prod_{j=1}^L \mu_j$ with noise vector $e^{(L)}$ satisfying

$$
\|e^{(L)}\|_\infty \le \bigl(1 + (L - 1) N\bigr) B \le L N B.
$$

Moreover, applying the same argument to each controlled-permutation step $C_{\mathrm{step}} = C_x \odot P_1 + (G - C_x) \odot P_0$ of a length-$L$ width-$5$ permutation branching program increases the noise bound by at most $2 N B$ per step (giving total noise at most $(1 + 2 L N) B$), so every $\mathrm{NC}^1$ circuit (via Barrington's theorem) evaluates with polynomial noise growth, enabling bootstrapping with a polynomial LWE modulus.

## Proof sketch

For any two ciphertexts $C_{\mathrm{fresh}}$ (noise $e_1$, bound $B$) and $P$ (noise $e_2$, bound $B_P$) encrypting bits $\mu_1, \mu_2 \in \{0, 1\}$, expanding the product phase gives

$$
(C_{\mathrm{fresh}} G^{-1}(P))^{\mathsf T} s = \mu_1 P^{\mathsf T} s + G^{-1}(P)^{\mathsf T} e_1 = \mu_1 \mu_2 G^{\mathsf T} s + (\mu_1 e_2 + G^{-1}(P)^{\mathsf T} e_1) \pmod q.
$$

Because $\mu_1 \in \{0, 1\}$ and every entry of $G^{-1}(P)$ lies in $\{0, 1\}$, the new noise has $\ell_\infty$-norm at most $B_P + N B$; the accumulated noise $B_P$ is never multiplied by $N$. Induction over $j = 1, \dots, L$ gives $\|e^{(L)}\|_\infty \le B + (L - 1) N B$. For a branching-program selector $C_x \odot P_1 + (G - C_x) \odot P_0$, since $G - C_x$ encrypts $1 - x$ with noise $-e_x$ of norm at most $B$, exactly one of $x$ or $1 - x$ equals $1$ while the two fresh-noise terms add at most $2 N B$.

## Depends on

- [The Gentry–Sahai–Waters (GSW) encryption scheme](gsw-scheme.md)
- [Noise growth of GSW encryption and NAND](gsw-noise-growth.md)

## Proof depends on

- [The Gentry–Sahai–Waters (GSW) encryption scheme](gsw-scheme.md)
- [Noise growth of GSW encryption and NAND](gsw-noise-growth.md)

## Sources

- Z. Brakerski and V. Vaikuntanathan, "Lattice-based FHE as secure as PKE", *ITCS 2014* ([DOI 10.1145/2554797.2554799](https://doi.org/10.1145/2554797.2554799)); full version, IACR ePrint 2013/541, Section 3, Claim 3.4.2, which bounds the fresh-noise term with high probability over key generation and encryption.
