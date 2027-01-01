# A finite test for Snaky certificates

A Snaky placement in $\mathbb Z^2$ is a translate of the image of

$$
S=\{(0,0),(1,0),(2,0),(3,0),(3,1),(4,1)\}
$$

under any of the eight signed permutations of the two coordinates. Let $M,B$
be disjoint finite sets of cells held by Maker and Breaker, respectively,
and let $n\ge 1$ be an integer.

An $n$-level certificate from $(M,B)$ is a finite nonempty rooted tree with
one lattice cell per vertex. The support of a subtree is the set of all its
labels, including its root. The tests are:

- Each root-to-leaf path has exactly $n$ vertices. Its labels are distinct,
  avoid $M\cup B$, and together with $M$ contain a Snaky placement.
- At every nonleaf, the supports of the subtrees rooted at its children
  have empty **common** intersection. The test is on the full family,
  not on each pair.

At each such branch, every possible reply cell is therefore absent from
some entire child subtree. The tests on a given tree are finite.

From the empty position even the existence of a certificate has a finite
test: put $a_1=1$ and
$a_{h+1}=1+a_h(1+a_h)$ for $h\ge 1$. A certificate exists if and only if
one exists with at most $a_n$ vertices and all labels in
$\{0,\ldots,a_n-1\}^2$. This bounds witnesses, not the board.

## Depends on

- Finite rooted trees, their paths and subtrees, and integer lattice cells.

## Proof depends on

- Induction on the number of levels, finite set intersections and the ranks of distinct integer coordinates.

## Expansion

Separate the path and support checks from pruning the tree and compressing
its coordinates. The coordinate bound concerns only the empty start.

## Sources

- [Legal Snaky strategy by the twenty-first Maker move](snaky-legal-strategy-twenty-one-moves.md) supplies only the six cells and the allowed symmetries and translations.
- The tree format is defined here. The finite test and size bound are derived here.
