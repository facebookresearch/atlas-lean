# Gibbs walk on OLA codes mixes in n log n steps

This page concerns a random walk on leaf-ordered rooted binary trees obtained by decoding a random walk on ordered leaf attachment (OLA) codes. It asks how many steps it takes until the tree the walk visits is exactly uniformly distributed.

**Setting.** Let $\widehat{\mathcal{RBT}}_n$ be the set of rooted binary tree topologies with $n\ge2$ leaves labeled $0,1,\dots,n-1$ (equivalently, with a linear order on the leaf set), and let $\mathcal C_{n-1}=\{(a_1,\dots,a_{n-1})\in\mathbb Z^{n-1} : -i<a_i<i\}$ be the set of OLA codes. The *OLA decoding* $\Psi:\mathcal C_{n-1}\to\widehat{\mathcal{RBT}}_n$ starts from the single leaf $0$ and, for $i=1,\dots,n-1$, subdivides the parent edge of the node labeled $a_i$ (a leaf if $a_i\ge0$, an internal node if $a_i<0$) with a new internal node labeled $-i$ and hangs leaf $i$ from it. A *Gibbs walk* on codes is the Markov chain on $\mathcal C_{n-1}$ in which each step chooses an index $i\in\{1,\dots,n-1\}$ uniformly at random and replaces $a_i$ by an integer chosen uniformly from $\{-i+1,\dots,i-1\}$. Applying $\Psi$ to its states gives a random walk on trees. Let $t^*$ be the number of steps after which the distribution of this walk on $\widehat{\mathcal{RBT}}_n$ is uniform.

**Theorem.** A Gibbs walk on codes that resamples one uniformly chosen entry at a time becomes exactly uniform on trees after an expected $\Theta(n\log n)$ steps. That is, the expected value of $t^*$ is $\Theta(n\log n)$.

## Depends on

- [Rooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md)

## Proof depends on

- [OLA encoding is a bijection onto bounded codes](ola-encoding-is-a-bijection-onto-bounded-codes.md)

## Expansion

The mixing statement is a coupon-collector argument: the walk is uniform once each entry $a_2,\dots,a_{n-1}$ has been resampled at least once.

## Sources

- Harry Richman, Cheng Zhang, Frederick A. Matsen, "Vector encoding of phylogenetic trees by ordered leaf attachment", *Bulletin of Mathematical Biology* 88(4) (2026), 58, Theorem 11, <https://doi.org/10.1007/s11538-026-01611-9> (preprint arXiv:2503.10169).
