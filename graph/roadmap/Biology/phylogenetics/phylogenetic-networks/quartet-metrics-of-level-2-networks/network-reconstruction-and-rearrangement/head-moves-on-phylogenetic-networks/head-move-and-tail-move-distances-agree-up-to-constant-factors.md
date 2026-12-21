# Head-move and tail-move distances agree up to constant factors

**Setting.** Work in tier-$k$ ($k>0$) of binary phylogenetic networks on a fixed leaf set (networks with exactly $k$ reticulations). A *head move* relocates the head of an edge $(u,v)$ (the endpoint $v$) to a subdivision point of another edge; a *tail move* relocates the tail $u$ of an edge $(u,v)$ to a subdivision point of another edge. Both are allowed only when the result is again a binary phylogenetic network, and both preserve the tier. Write $d_{\mathrm{Head}}$ and $d_{\mathrm{Tail}}$ for the induced distances.

**Theorem (tail by head).** Any single valid tail move can be replaced by a sequence of at most $15$ head moves.

**Theorem (head by tail).** If a head move turns $N$ into $N'$, and $N,N'$ are not two non-isomorphic tier-1 networks on two leaves, then $N$ and $N'$ are joined by a sequence of at most $16$ tail moves.

**Corollary.** On tier-$k$ with $k>0$ and at least three leaves,

$$d_{\mathrm{Head}}(N,N')\le 15\, d_{\mathrm{Tail}}(N,N'),\qquad d_{\mathrm{Tail}}(N,N')\le 16\, d_{\mathrm{Head}}(N,N').$$

In particular, connectivity of a tier under either move type implies connectivity under the other.

## Proof depends on

- [Replacing a tail move by at most 15 head moves](tail-move-by-head-moves.md)
- [Replacing a head move by at most 16 tail moves](head-move-by-tail-moves.md)

## Sources

- Remie Janssen, "Heading in the right direction? Using head moves to traverse phylogenetic network space", arXiv:1810.09795: Definitions 5–6; Lemmas 18–23 and Theorem 3 (tail move by at most 15 head moves); Lemmas 24–28, Propositions 1–2 and Theorem 4 (head move by at most 16 tail moves). <https://doi.org/10.48550/arXiv.1810.09795> Published version: Journal of Graph Algorithms and Applications 25 (2021) 263–310, <https://doi.org/10.7155/jgaa.00559>.
