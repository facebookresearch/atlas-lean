# Extension property of omnitigs

Let `G` be a multigraph in which every node reaches
every node by a walk, let `f` be a join arc (some arc `f' ≠ f` has the same head `h(f)`), let
`f :: W` (the walk `fW`) be an omnitig, and let `x` be the head of the last arc of `fW`. Say that an
arc `g` reaches back when a walk of `G` that avoids `f`, that is a walk of `G ∖ f`, leads from the
head of `g` to `h(f)`; the walk may be empty. Call `g` the unique candidate when `g ≠ f`, `g`
leaves `x`, `g` reaches back, and every arc `g' ≠ f` that leaves `x` and reaches back equals `g`.
Then:

1. (a) for every arc `g`, if `fWg` is an omnitig, then `g` is the unique candidate; (b) if no arc
   of `W` has head `h(f)`, then `fWg` is an omnitig for the unique candidate `g`, if there is one;
2. at most one arc `g` makes `fWg` an omnitig;
3. for every duplicate-free list `out` whose members are exactly the arcs `e ≠ f` leaving `x`,
   and every oracle `reach` that accepts a node `v` exactly when a walk of `G` avoiding `f` leads
   from `v` to `h(f)`, the step `extensionStep G reach out` costs `out.length` oracle queries,
   one per candidate arc, and, if no arc of `W` has head `h(f)`, it returns `some g` exactly when
   `fWg` is an omnitig.

The source states the equivalence of (1a) and (1b) for every omnitig `fW`, with `g` ranging over
all arcs. Both changes are needed: in the multigraph with one node and two loops `a = f` and `b`,
for `W = []` the walk `[a, b]` is an omnitig although `a` also leaves `x` and reaches back, and
for `W = [b]` the walk `[a, b, b]` is not an omnitig although `b` is the unique candidate.

## Remarks

In the source, by M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli (arXiv:2002.10498v3), graphs are strongly connected and not a single closed path, and may have parallel arcs and self-loops (Section 3). The source states that at most one arc extends an omnitig $fW$ with $f$ a join arc to the right in the paragraph before its Theorem 6, from its X- and Y-intersection properties (Section 2). It pairs its Theorem 6 (Extension Property) with its Theorem 7, from Georgiadis, Italiano and Parotsidis: after $O(m+n)$-time preprocessing of $G$ ($n$ nodes, $m$ arcs), an $O(n)$-space data structure, "given a node $w$ and an arc $f$, tests in $O(1)$ worst-case time if there is a path from $w$ to $h(f)$ in $G \setminus f$". It then decides the extension of $fW$ with one such query per arc leaving the head $x$ of the last arc of $fW$, that is $O(d^+(x))$ time per extension step, and constant time per step after its transformation of $G$ into a graph of constant degree with $O(m)$ nodes and arcs (Section 6.1). That procedure rests on its Theorem 6, and without item 3's condition that no arc of $W$ has head $h(f)$ this fails: the procedure can return an arc that does not extend $fW$, see the Expansion. The ICALP 2021 paper (LIPIcs 198, paper 43) numbers Theorems 6 and 7 the same, and the journal version (ACM Transactions on Algorithms 20(1)) numbers them 2.2 and 2.3.

## Expansion

Derived here, not stated in the source: without item 3's condition on $W$, the source's extension procedure can return an arc that does not extend $fW$. Let $G$ have nodes $p, q, r$ and arcs $f\colon p\to q$, $y\colon q\to r$, $f'\colon r\to q$ and $z\colon r\to p$, which make it strongly connected and not a single closed path, with $f$ a join arc, as $f'$ also enters $q$; and take $W = yf'y$, whose arc $f'$ has head $h(f) = q$. Then $fW$ is an omnitig, and $f'$ is the only arc leaving the head $x = r$ of its last arc from whose head $h(f) = q$ is reached in $G\setminus f$, since $z$ leads to $p$, whose only out-arc is $f$; so the procedure finds $f'$ as the only candidate. Yet $fWf'$ is not an omnitig: $zf$ is a forbidden path from the tail $r$ of its last arc to the head $q$ of its third, with first arc $z \ne f'$ and last arc $f \ne f'$.

## Sources

- M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice to theory: safe, complete and linear-time*, ICALP 2021; arXiv:2002.10498v3, Theorem 6 (Extension Property) and its proof in Section 5.
