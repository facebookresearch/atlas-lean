# Millionaires’ comparison with a short high block or an imperfect tree

For positive bit length $\ell$ and block width $m$, CrypTFlow2 splits each unsigned input into $q=\lceil\ell/m\rceil$ blocks. The low $q-1$ blocks have width $m$. The high block has width $r=\ell\bmod m$ if $m$ does not divide $\ell$, and $r=m$ otherwise. For each block of width $w$, the two leaf transfers in the [comparison protocol](millionaires-comparison-tree.md) are [one-out-of-$2^w$ transfers](block-choice-oblivious-transfer.md) of bits. In particular, the high block uses a table of length $2^r$.

If $q$ is not a power of two, the paper groups the leaves into maximal perfect binary subtrees. It takes a perfect subtree of $2^\alpha$ leaves, where $2^\alpha<q<2^{\alpha+1}$, recurses on the remaining $q-2^\alpha$ leaves, and combines the two roots using the [high/low comparison rule](concatenated-block-comparison.md). At a join the low child's less-than bit affects the parent’s comparison only when the high parts are equal. The parties output the less-than shares at the final root.

## Expansion

The general-case paragraph specifies these changes, while the printed correctness induction indexes equal-width, perfect-tree levels. A proof for the general traversal must specify the contiguous block interval at each root and track both its less-than and equality shares through joins of unequal subtrees, so that the final shares reconstruct to $\mathbf 1\{x<y\}$ for the full inputs $x,y$. The [perfect-tree induction](millionaires-tree-correctness.md) is the comparison case to start from.

## Depends on

- [The perfect-tree millionaires’ protocol](millionaires-comparison-tree.md)
- [One-out-of-$k$ oblivious transfer of strings](block-choice-oblivious-transfer.md)
- [Strict comparison of two concatenated unsigned blocks](concatenated-block-comparison.md)

## Proof depends on

- [Less-than and equality reconstruction in a perfect comparison tree](millionaires-tree-correctness.md)

## Sources

- Deevashwer Rathee et al., [CrypTFlow2: Practical 2-Party Secure Inference](https://doi.org/10.1145/3372297.3417274), ACM CCS 2020. [Author's version, p. 5, §3.1](https://arxiv.org/pdf/2010.06457v1#page=5), “General case,” footnote 8, and Equation (1).
