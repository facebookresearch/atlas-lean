# Correctness of FORS public-key reconstruction

With the parameters, seeds and address of [FORS](fors-few-time-signatures.md) ($k \cdot 2^a \le 2^{32}$), for every byte string $md$ of at least $\lceil k a / 8 \rceil$ bytes, reconstructing from the honest signature returns the FORS public key:

$$
\mathrm{fors\_pkFromSig}\big(\mathrm{fors\_sign}(md, \mathrm{SK.seed}, \mathrm{PK.seed}, \mathrm{ADRS}),\ md,\ \mathrm{PK.seed},\ \mathrm{ADRS}\big) = \mathrm{PK}_{\mathrm{FORS}} .
$$

In particular the reconstructed key does not depend on $md$. More precisely, for each tree $i < k$: $0 \le \mathit{indices}[i] < 2^a$; for $j \le a$ the tree index is $\iota_j = i \cdot 2^{a-j} + \lfloor \mathit{indices}[i] / 2^j \rfloor$, and for $j < a$ it has the parity of $\lfloor \mathit{indices}[i] / 2^j \rfloor$, so both branches of the reconstruction divide exactly and $\iota_{j+1} = \lfloor \iota_j / 2 \rfloor$; and the node after $j$ steps is $\nu_j = N(\iota_j, j)$, so $\nu_a = N(i, a)$.

## Proof sketch

Each index is $a$ bits, so it is below $2^a$. Since $i \cdot 2^{a-j}$ is even for $j < a$, the parity of $\iota_j$ is that of $\lfloor \mathit{indices}[i]/2^j \rfloor$, and $\iota_j \oplus 1 = i \cdot 2^{a-j} + (\lfloor \mathit{indices}[i]/2^j \rfloor \oplus 1)$ is the index of the sibling in $\mathrm{AUTH}_i[j]$. Induct on $j$: the base case is the leaf $N(\iota_0, 0) = \mathbf{F}(\mathrm{PK.seed}, \mathrm{ADRS}[0, \iota_0], sk_{\iota_0})$ and the step is the defining equation of $N(\iota_{j+1}, j+1)$, whose children are $N(2\iota_{j+1}, j)$ and $N(2\iota_{j+1} + 1, j)$, the current node being the left one exactly when $\iota_j$ is even. Splitting the honest signature into blocks of $(a+1)n$ bytes returns the secret value and path that signing wrote for each tree.

## Depends on

- [FORS few-time signatures](fors-few-time-signatures.md)

## Sources

- National Institute of Standards and Technology, "Stateless Hash-Based Digital Signature Standard", Federal Information Processing Standards Publication 205, 2024, doi:10.6028/NIST.FIPS.205, <https://doi.org/10.6028/NIST.FIPS.205>: Section 4.2 (tree indices of FORS_TREE addresses), Section 8.3 (Algorithm 16) and Section 8.4 (Algorithm 17).
