# Security equivalence of the McEliece and Niederreiter cryptosystems

For any linear code family and error weight $t$, one-wayness of the McEliece cryptosystem is tightly equivalent in polynomial time to one-wayness of the Niederreiter cryptosystem.

Let $\mathcal{C}$ be a distribution over binary $[n, k]$ linear codes equipped with a $t$-error decoder ($1 \le k < n$, $1 \le t \le n$, $r = n - k$). Consider public keys $G' = S G P \in \mathbb{F}_2^{k \times n}$ for McEliece and $H' = M H P \in \mathbb{F}_2^{r \times n}$ for Niederreiter drawn from the same code distribution with uniform invertible $S \in \mathrm{GL}_k(\mathbb{F}_2)$, $M \in \mathrm{GL}_r(\mathbb{F}_2)$, and permutation $P$.

1. Given any algorithm $\mathcal{A}$ that inverts McEliece ciphertexts $(G', \mu G' + e)$ with probability $\varepsilon$ in time $T$, there is an algorithm $\mathcal{B}$ that inverts Niederreiter ciphertexts $(H', H' e^{\mathsf T})$ with identical probability $\varepsilon$ in time $T + O(n^3)$.
2. Conversely, given any algorithm $\mathcal{B}$ that inverts Niederreiter ciphertexts $(H', H' e^{\mathsf T})$ with probability $\varepsilon$ in time $T$, there is an algorithm $\mathcal{A}$ that inverts McEliece ciphertexts $(G', \mu G' + e)$ with identical probability $\varepsilon$ in time $T + O(n^3)$.

The equivalence holds equally for key-recovery attacks because the nullspace of $H'$ equals the row space of $G'$.

## Proof sketch

For (1), given $(H', s = H' e^{\mathsf T})$, compute a random basis $G' \in \mathbb{F}_2^{k \times n}$ of $\ker(H')$ by Gaussian elimination and multiply by a uniform $S \in \mathrm{GL}_k(\mathbb{F}_2)$, yielding the exact McEliece public-key distribution. Find any particular solution $y_0 \in \mathbb{F}_2^n$ with $H' y_0^{\mathsf T} = s$, sample a uniform $\mu_0 \in \mathbb{F}_2^k$, and pass $(G', c = y_0 + \mu_0 G')$ to $\mathcal{A}$. Since $y_0 - e \in \ker(H') = \mathrm{row}(G')$, $c = \mu G' + e$ for a uniform $\mu \in \mathbb{F}_2^k$; recovering $\mu$ immediately yields $e = c - \mu G'$. For (2), given $(G', c = \mu G' + e)$, compute a random parity-check matrix $H'$ for $\mathrm{row}(G')$ (left-multiplied by a uniform $M \in \mathrm{GL}_r(\mathbb{F}_2)$) and pass $(H', H' c^{\mathsf T}) = (H', H' e^{\mathsf T})$ to $\mathcal{B}$; recovering $e$ determines $\mu G' = c - e$ and hence $\mu$ uniquely by solving the full-rank linear system.

## Depends on

- [McEliece public-key encryption scheme](mceliece-public-key-encryption.md)
- [Niederreiter dual code-based cryptosystem](niederreiter-cryptosystem.md)
- [Dual of the code with a given parity-check matrix](../../../../../../InformationTheory/error-correcting-codes/linear-codes/dual-of-parity-check.md)

## Proof depends on

- [McEliece public-key encryption scheme](mceliece-public-key-encryption.md)
- [Niederreiter dual code-based cryptosystem](niederreiter-cryptosystem.md)
- [Dual of the code with a given parity-check matrix](../../../../../../InformationTheory/error-correcting-codes/linear-codes/dual-of-parity-check.md)
- [Existence of the reduced row echelon form](../../../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- Y. X. Li, R. H. Deng, and X. M. Wang, "On the equivalence of McEliece's and Niederreiter's public-key cryptosystems", *IEEE Transactions on Information Theory* 40(1), 1994, Sections II–III ([DOI 10.1109/18.272496](https://doi.org/10.1109/18.272496)).
- R. Overbeck and N. Sendrier, "Code-based cryptography", in *Post-Quantum Cryptography*, Springer, 2009, Chapter 4, Section 3.2 ([DOI 10.1007/978-3-540-88702-7_4](https://doi.org/10.1007/978-3-540-88702-7_4)).
