# Reconstruction in the perfect-tree millionaires’ protocol

Let $q=2^h$ and $\ell=mq$ with integers $h\ge 0$ and $m\ge 1$. Run the [perfect-tree protocol](millionaires-comparison-tree.md) on unsigned $\ell$-bit inputs $x$ and $y$. At level $i$ (the leaves are level $0$), node $j$, for $0\le j<q/2^i$, represents $2^i$ consecutive blocks starting at block $2^i j$. Let $X$ and $Y$ be the corresponding unsigned chunks of $x$ and $y$, respectively. XORing the two parties' less-than shares at that node gives $\mathbf 1\{X<Y\}$; XORing their equality shares gives $\mathbf 1\{X=Y\}$. In particular the two output bits at the root XOR to $\mathbf 1\{x<y\}$.

## Proof sketch

Induct from the leaves. At a leaf $j$, the [transfer](block-choice-oblivious-transfer.md) returns the table entry selected by $y_j$. This gives $P_1$ the mask held by $P_0$ XORed with the indicated comparison bit, for each of less-than and equality. At a parent, the [ideal AND](../../signatures-and-protocols/secure-multiparty-computation/semi-honest-mpc-foundations/ot14-shared-multiplication.md) reconstructs to the AND of the two child bits supplied to it. Hence the parent's less-than shares reconstruct to the high child's less-than bit XORed with the AND of high equality and low less-than. The [concatenation rule](concatenated-block-comparison.md) identifies that bit with strict comparison of the parent chunks. The equality shares reconstruct to the conjunction of the two child equalities.

## Depends on

- [The perfect-tree millionaires’ protocol](millionaires-comparison-tree.md)
- [Additive secret sharing and reconstruction](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/additive-secret-sharing.md)

## Proof depends on

- [One-out-of-$k$ oblivious transfer of strings](block-choice-oblivious-transfer.md)
- [Shared multiplication of two bits: the ideal AND interface](../../signatures-and-protocols/secure-multiparty-computation/semi-honest-mpc-foundations/ot14-shared-multiplication.md)
- [Strict comparison of two concatenated unsigned blocks](concatenated-block-comparison.md)

## Sources

- Deevashwer Rathee et al., [CrypTFlow2: Practical 2-Party Secure Inference](https://doi.org/10.1145/3372297.3417274), ACM CCS 2020. [Author's version, p. 5, §3.1](https://arxiv.org/pdf/2010.06457v1#page=5), “Correctness and security,” Equation (1), and Algorithm 1, steps 9–19.
