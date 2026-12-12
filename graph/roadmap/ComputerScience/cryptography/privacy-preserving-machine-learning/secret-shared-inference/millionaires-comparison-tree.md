# The perfect-tree millionaires’ protocol

Let $m\ge 1$ and $h\ge 0$ be integers, $q=2^h$, and $\ell=mq$. Party $P_0$ holds an unsigned $\ell$-bit integer $x$ and $P_1$ holds an unsigned $\ell$-bit integer $y$. Each splits its input into $q$ blocks of $m$ bits, indexed from $0$ (least significant) to $q-1$ (most significant). CrypTFlow2's Algorithm 1 computes Boolean shares for the [millionaires’ comparison](millionaires-functionality.md) as follows.

**Leaves.** For each block $j$, party $P_0$ samples two fresh independent uniform bits $a_j,b_j$. For each $0\le k<2^m$ it forms the entries

$$
s_{j,k}=a_j\oplus\mathbf 1\{x_j<k\},\qquad
 t_{j,k}=b_j\oplus\mathbf 1\{x_j=k\}.
$$

Party $P_0$ keeps $a_j,b_j$ as its less-than and equality shares. In two separate [one-out-of-$2^m$ transfers](block-choice-oblivious-transfer.md) it offers first the $s$ table, then the $t$ table. Party $P_1$ uses its own block $y_j$ as its choice both times, keeping $s_{j,y_j},t_{j,y_j}$ as its corresponding shares.

**Internal nodes.** At each of the $h$ levels, pair adjacent nodes: node $2j+1$ is the high child and node $2j$ the low child of parent $j$. Write $L$ for a less-than bit and $E$ for an equality bit. On their shares, the parties compute

$$
L=L_{\rm hi}\oplus(E_{\rm hi}\wedge L_{\rm lo}),\qquad E=E_{\rm hi}\wedge E_{\rm lo}.
$$

Each AND is an ideal call on Boolean shares, returning fresh XOR shares of the AND of the reconstructed inputs. The XOR is local: each party XORs its own two shares. Each party outputs its share of $L$ at the root; when $q=1$, that root is the sole leaf.

## Related statements

The [reconstruction theorem](millionaires-tree-correctness.md) follows the bits up this tree. [Semi-honest security](millionaires-hybrid-security.md) concerns what either party can learn during the execution. For other block lengths or tree shapes, see the [general-case construction](millionaires-general-blocks.md).

## Depends on

- [Millionaires’ comparison with Boolean-shared output](millionaires-functionality.md)
- [One-out-of-$k$ oblivious transfer of strings](block-choice-oblivious-transfer.md)
- [Shared multiplication of two bits: the ideal AND interface](../../signatures-and-protocols/secure-multiparty-computation/semi-honest-mpc-foundations/ot14-shared-multiplication.md)

## Proof depends on

None.

## Sources

- Deevashwer Rathee et al., [CrypTFlow2: Practical 2-Party Secure Inference](https://doi.org/10.1145/3372297.3417274), ACM CCS 2020. [Author's version, p. 5](https://arxiv.org/pdf/2010.06457v1#page=5): §3, opening description of the AND functionality; §3.1, “Intuition” and Algorithm 1, steps 1–19.
