# Block-recursive millionaires' comparison from oblivious transfer

CrypTFlow2's millionaires' protocol gives two parties XOR shares of the strict comparison of their unsigned inputs. Algorithm 1 gives the following equal-width, perfect-tree construction.

Let $m,\ell\ge 1$ be integers with $\ell=mq$ and $q=2^d$ for an integer $d\ge 0$. Party $P_0$ holds $x$ and party $P_1$ holds $y$, where $0\le x,y<2^\ell$ are integers. Put $M=2^m$ and write $x=\sum_{j=0}^{q-1}x_jM^j$ and $y=\sum_{j=0}^{q-1}y_jM^j$ with digits in $\{0,\ldots,M-1\}$. Block $0$ is the least significant. Write $[A]$ for the bit that is $1$ if $A$ holds and $0$ otherwise. Shares $u_0,u_1$ of a bit $u$ satisfy $u_0\oplus u_1=u$, where $\oplus$ is XOR. The ideal shared AND takes one share of each of two bits from each party, reconstructs the two input bits $u,v$ internally, and returns $r$ to $P_0$ and $r\oplus(u\wedge v)$ to $P_1$ for a fresh uniform bit $r$.

**Leaves.** For each $0\le j<q$, party $P_0$ chooses independent uniform bits $L_{0,j}^{(0)}$ and $E_{0,j}^{(0)}$, freshly for that leaf. It sends the bit vectors with entries $L_{0,j}^{(0)}\oplus[x_j<k]$ and $E_{0,j}^{(0)}\oplus[x_j=k]$, indexed by $0\le k<M$, to two separate ideal block-choice transfers. Party $P_1$ gives choice $y_j$ to both calls and records the two selected bits as $L_{0,j}^{(1)}$ and $E_{0,j}^{(1)}$, respectively.

**Internal nodes.** For $1\le i\le d$ and $0\le j<q/2^i$, the low child is $(i-1,2j)$ and the high child is $(i-1,2j+1)$. Each party $P_b$, for $b\in\{0,1\}$, supplies its shares $L_{i-1,2j}^{(b)}$ and $E_{i-1,2j+1}^{(b)}$ to shared AND and receives a share $T_{i,j}^{(b)}$. It sets $L_{i,j}^{(b)}=L_{i-1,2j+1}^{(b)}\oplus T_{i,j}^{(b)}$. A separate shared AND on the two children's equality shares returns $E_{i,j}^{(b)}$ to $P_b$.

**Claim.** For every such input and every choice of masks, the parties' outputs $L_{d,0}^{(0)}$ and $L_{d,0}^{(1)}$ satisfy

$$L_{d,0}^{(0)}\oplus L_{d,0}^{(1)}=[x<y].$$

If $q=1$, the sole leaf is the root and no shared AND is called.

## Proof

At each node $(i,j)$, the two less-than shares reconstruct the comparison of the corresponding groups of digits $2^ij$ through $2^i(j+1)-1$, read in decreasing index order. The two equality shares reconstruct equality of those same groups. Selection by $y_j$ and cancellation of the leaf masks prove this at $i=0$. At an internal node, the two ideal shared AND calls and the local XOR implement the two components of the unsigned concatenation identity. Induction gives the invariant at the root, which covers all digits of both inputs.

## Depends on

- [Ideal oblivious transfer with a block choice](ideal-block-choice-bit-ot.md)
- [Shared multiplication from 1-out-of-4 oblivious transfer](../../signatures-and-protocols/secure-multiparty-computation/semi-honest-mpc-foundations/ot14-shared-multiplication.md) — only the interface for shared multiplication of bits, not its implementation.

## Proof depends on

- [Reconstruction of comparison shares at an oblivious-transfer leaf](ot-leaf-comparison-share-reconstruction.md)
- [Comparison and equality of unsigned concatenations](unsigned-concatenation-comparison.md)

## Remarks

The reconstruction invariant also applies to unequal block widths and other ordered binary tree shapes: use each leaf's own width for its transfers, and join adjacent digit groups using the total width of the low child. This does not specify an irregular tree schedule. The claim is about correctness of reconstruction, not simulation-based security.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, and Rahul Sharma, “CrypTFlow2: Practical 2-Party Secure Inference,” ACM CCS, 2020. [Author-deposited version](https://arxiv.org/html/2010.06457v1), §3.1, Equation (1), Algorithm 1, lines 1–21, and the correctness argument immediately following it.
