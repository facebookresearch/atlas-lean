# When the binary tree with minimal Sackin index is unique

For every $n\ge1$, exactly one binary [rooted tree](sackin-index.md) with $n$ leaves, up to isomorphism, has minimal Sackin index among binary trees with $n$ leaves if and only if $n\in\{2^m-1,\,2^m,\,2^m+1\}$ for some integer $m\ge1$.

## Depends on

- [Sackin index of a rooted tree](sackin-index.md), for binary trees, their isomorphism classes and the Sackin index.

## Proof depends on

- [Number of binary tree shapes with minimal Sackin index](number-of-sackin-minimal-trees.md), whose recursion for the number $s(n)$ of minimizers the proof evaluates.

## Expansion

The claim is that $s(n)=1$ exactly for these $n$, with $s(1)=1$. At a power of two the recursion allows only the equal split, so $s(2^m)=\binom{s(2^{m-1})+1}{2}=1$ by induction. For $n=2^m-1\ge3$ and $n=2^m+1$, the bounds leave only $(2^{m-1},2^{m-1}-1)$ and $(2^{m-1}+1,2^{m-1})$, respectively. These are unequal splits and give $s(n)=1$ by induction from $s(1)=s(2)=1$.

For every other $n$, put $k=\lceil\log_2 n\rceil$, so $2^{k-1}+2\le n\le2^k-2$. If $n=2r$, both $(r,r)$ and $(r+1,r-1)$ are admissible: the equal split contributes through $f(n)$, and the unequal split contributes to the sum. If $n=2r+1$, both $(r+1,r)$ and $(r+2,r-1)$ are admissible unequal splits. Indeed, for odd $n$ the bounds sharpen to $2^{k-1}+3\le n\le2^k-3$. In both cases the smaller part is at least $2^{k-2}$ and the larger part at most $2^{k-1}$ for each split. Each split gives at least one tree, so $s(n)\ge2$.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 3.1, Corollary 1 (p. 528) and its proof (pp. 528–529). The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).
