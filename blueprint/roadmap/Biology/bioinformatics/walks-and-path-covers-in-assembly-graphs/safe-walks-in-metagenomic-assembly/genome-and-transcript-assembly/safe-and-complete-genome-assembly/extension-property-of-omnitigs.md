# An omnitig whose first arc is a join arc has at most one extension to the right

**Setting.** Let $G$ be a strongly connected directed graph that is not a single closed path. For an arc $e$ write $t(e)$ and $h(e)$ for its tail and head. An arc $f$ is a *join* arc if $h(f)$ has in-degree at least two, and $G\setminus f$ is $G$ with the arc $f$ removed. Omnitigs are as in [Omnitig](../../../omnitigs-and-safe-walks-in-genome-assembly/is-omnitig.md).

**Theorem (at most one extension).** Let $fW$ be an omnitig of $G$, where $f$ is a join arc. Then $fW$ has at most one extension to the right by an arc: at most one arc $g$ makes $fWg$ an omnitig.

## Remarks

The source states more, as its Theorem 6 (Extension Property): for an omnitig $fW$ of $G$ with $f$ a join arc, $fWg$ is an omnitig if and only if $g$ is the only arc with $t(g)=h(W)$ such that there is a path from $h(g)$ to $h(f)$ in $G\setminus f$. Its graphs may have parallel arcs and self-loops (Section 3), so nothing in its setting rules out the two examples below, each strongly connected and not a single closed path; they are derived here and are not in the source. They show that the equivalence fails in each direction.

**One node, two loops.** Let $G$ have one node $v$ and two loops $a$ and $b$, and take $f = a$ and $W$ empty, so that $h(W) = h(f) = v$. Then $ab$ is an omnitig, as a forbidden path would be a loop at $v$ other than both $b$ and $a$. Yet $a$ and $b$ both leave $h(W)$ and reach $h(f)$ in $G\setminus f$, along the loop $b$, so no arc is the only one, and the equivalence says that no $fWg$ is an omnitig.

**Three nodes, no loops.** Let $G$ have nodes $p, q, r$ and arcs $f\colon p\to q$, $y\colon q\to r$, $f'\colon r\to q$ and $z\colon r\to p$, and take $W = yf'y$. Then $fW$ is an omnitig, and $f'$ is the only arc leaving $h(W) = r$ from whose head $h(f) = q$ is reached in $G\setminus f$, since $z$ leads to $p$, whose only out-arc is $f$. Yet $fWf'$ is not an omnitig: $zf$ is a forbidden path from the tail $r$ of its last arc to the head $q$ of its third, with first arc $z \ne f'$ and last arc $f \ne f'$.

The source pairs the equivalence with its Theorem 7, from Georgiadis, Italiano and Parotsidis: after $O(m+n)$-time preprocessing of $G$ ($n$ nodes, $m$ arcs), a data structure answers each query "does $w$ reach $h(f)$ in $G\setminus f$?", for a node $w$ and an arc $f$, in $O(1)$ worst-case time. It then decides the extension of $fW$ with one such query per arc leaving $h(W)$, that is $O(d^+(h(W)))$ time per extension step, and constant time per step after its transformation of $G$ into a graph of constant degree with $O(m)$ nodes and arcs. That procedure rests on the equivalence: in the second example it finds $f'$ as the only candidate, although $fWf'$ is not an omnitig.

## Depends on

- [Omnitig](../../../omnitigs-and-safe-walks-in-genome-assembly/is-omnitig.md)

## Expansion

As $f$ is a join arc, some arc $f'\ne f$ also enters $h(f)$, and strong connectivity gives a closed path $C$ through $f'$. Let $fWg = e_0e_1\cdots e_\ell$ be an omnitig, so that $e_0 = f$ and $e_\ell = g$, and let $k$ be the largest index in $1,\dots,\ell$ for which $t(e_k)$ lies on $C$; there is one, as $t(e_1) = h(f)$ does. The part of $C$ from $t(e_k)$ to $h(f)$ is a non-empty path whose last arc, $f'$, is not $e_0$, so its first arc is $e_k$, or it would be a forbidden path. If $k$ were smaller than $\ell$, the head $t(e_{k+1})$ of $e_k$ would then lie on $C$ too, so $k = \ell$: $C$ passes through $h(W) = t(g)$ and leaves it by $g$. As $C$ leaves each of its nodes by a single arc, at most one $g$ makes $fWg$ an omnitig.

## Sources

- Massimo Cairo, Romeo Rizzi, Alexandru I. Tomescu and Elia C. Zirondelli, "Genome assembly, from practice to theory: safe, complete and linear-time", arXiv:2002.10498v3 (2020); published in ICALP 2021, LIPIcs 198, paper 43, <https://doi.org/10.4230/LIPIcs.ICALP.2021.43>, and in ACM Transactions on Algorithms 20(1), <https://doi.org/10.1145/3632176>; numbering as in arXiv v3: Section 2, the paragraph before Theorem 6 (at most one arc extends an omnitig, by the X- and Y-intersection properties), Theorem 6 (Extension Property) with its proof in Section 5, Theorem 7 (constant-time reachability under one arc removal, from Georgiadis, Italiano and Parotsidis), Section 3 (graphs, which may have parallel arcs and self-loops), and Section 6.1 (constant-degree transformation); the ICALP paper numbers Theorems 6 and 7 the same, and the journal version numbers them 2.2 and 2.3.
