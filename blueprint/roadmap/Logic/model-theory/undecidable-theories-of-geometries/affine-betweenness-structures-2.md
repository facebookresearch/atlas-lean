# Line, flat and extension predicates for affine betweenness

Affine betweenness structures, their unrestricted and finite unary expansion theories,
lines, linearly regular flats, and linear extension, as defined by A. Kuusisto, J. Meyers,
and J. Virtema, *Undecidable First-Order Theories of Affine Geometries*, Section 2.3,
Logical Methods in Computer Science 9(4:26), 2013,
https://doi.org/10.2168/LMCS-9(4:26)2013; https://arxiv.org/abs/1310.8200v3.

The ambient space is real Euclidean space of dimension $n+1$. Write $B(s,t,u)$ for
$d(s,u)=d(s,t)+d(t,u)$. A line in $T$ is a collinear subset $L$ of $T$ containing two distinct
points and satisfying this closure condition: for every pair of distinct points $s,t$ of $L$ and
every $u$ in $T$, if $B(s,u,t)$ or $B(s,t,u)$, then $u$ is in $L$. A linearly regular $m$-flat is a
nonempty set $U$ whose affine span has dimension $m$, in which every line is dense in its own affine
span and any two distinct lines with intersecting affine spans meet in $U$. A set $T$ extends
linearly in dimension $m$ if there are a linearly regular $m$-flat $S$, a point $x$ in both $S$ and
$T$, and a radius $r>0$ such that every $u$ in $S$ with $d(x,u)\lt r$ belongs to $T$. A unary mark is
any subset of $T$, including the empty subset; the unrestricted and finite expansion theories
consist of the sentences true for every mark and for every finite mark, respectively.
