# The radius-based RRT* tree update

Fix an integer $d\ge 2$, a free region $X_{\mathrm{free}}\subseteq\mathbb R^d$, a root $s\in X_{\mathrm{free}}$, constants $\gamma,\eta>0$, and a sequence $(x_i)_{i\ge 1}$ of samples in $X_{\mathrm{free}}$. Supply a steering map $S$ that proposes a point on the segment from $v$ toward $x$, no farther than $\eta$ from $v$, when given $(v,x)$. Fix a nonnegative cost $c$ on directed polygonal paths that vanishes on constant paths and does not decrease under extension. Write $c([v,w])$ for the cost of traversing the segment from $v$ to $w$, and $C(v)$ for the cost of the current directed tree path from $s$ to $v$. Fix deterministic vertex ordering and nearest-neighbor tie-breaking. Consider runs in which proposals that pass the segment test are distinct from the current vertices.

Start with the tree consisting of $s$ alone. For each $i\ge 1$, let $u$ be a current vertex nearest to $x_i$ in Euclidean distance and put $w=S(u,x_i)$. Leave the tree unchanged if $[u,w]$ is not contained in $X_{\mathrm{free}}$. Otherwise, with $m$ the number of vertices before insertion, take $A$ to be the old vertices at distance at most $\min\{\gamma(\log m/m)^{1/d},\eta\}$ from $w$. Insert $w$ and give it parent $u$ unless a vertex $v\in A$ with $[v,w]\subseteq X_{\mathrm{free}}$ offers a strictly smaller value of $C(v)+c([v,w])$; in that case use the first minimizer in the fixed order. Then visit $v\in A$ in that order and replace the incoming edge of $v$ by $(w,v)$ whenever $[w,v]\subseteq X_{\mathrm{free}}$ and $C(w)+c([w,v])<C(v)$, using the current tree costs. The output after $n$ samples is the resulting rooted tree.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, Sampling-based Algorithms for Optimal Motion Planning, The International Journal of Robotics Research (2011), Algorithm 6, manuscript pp. 15–16, https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf.
