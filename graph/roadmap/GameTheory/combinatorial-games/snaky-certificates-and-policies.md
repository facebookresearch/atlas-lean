# Snaky certificates and total Maker policies

Use the [play of a Maker policy against a list of replies](play-of-a-maker-policy-against-a-reply-list.md)
with $n\ge 1$ Maker moves on $\mathbb Z^2$, except that the initial sets
$M_0,B_0$ can be any disjoint finite sets of cells. Write $M_k,B_k$ for
the sets after $k$ complete rounds. The policy must be fresh on every input,
including zero moves left and overlapping sets. A legal reply list requires
only the first $n-1$ replies to be free when played, none when $n=1$.

There is an $n$-level [certificate](snaky-certificate-test.md) from
$(M_0,B_0)$ if and only if there exists a single fresh Maker policy giving
all the following outcomes for every legal reply list $\beta$:

- At each $0\le k<n$, the sets $M_k,B_k$ are disjoint, with sizes
  $|M_0|+k$ and $|B_0|+k$, respectively.
- $M_n$ contains a Snaky placement, has size $|M_0|+n$ and is disjoint
  from $B_{n-1}$. There is no condition on $\beta_{n-1}$ or later replies.

Given a certificate, the policy can be chosen to make all $n$ moves on
these plays from its labels, without taking a tree vertex or the history
as an extra argument.

## Depends on

- [Play of a Maker policy against a list of replies](play-of-a-maker-policy-against-a-reply-list.md)
- [Snaky placements and the path and support tests for certificates](snaky-certificate-test.md)

## Proof depends on

- Existence of a free cell outside any finite set, induction on the remaining moves, and the size change on adjoining a fresh cell.

## Expansion

Separate selection of a move from a compatible subtree, with a fresh
fallback on all other inputs, from the legal-prefix invariants. In the
reverse direction, isolate the finite family of continuations that covers
all replies to the first move.

## Sources

- [Play of a Maker policy against a list of replies](play-of-a-maker-policy-against-a-reply-list.md) supplies the policy, round updates and legality conventions.
- The equivalence, including the policy construction and state guarantees for arbitrary starting positions as above, is derived here.
