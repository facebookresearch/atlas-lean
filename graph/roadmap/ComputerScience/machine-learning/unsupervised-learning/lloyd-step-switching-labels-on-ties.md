# A two-label Lloyd step that switches labels on ties

Let $I$ be a finite set and $x_i\in\mathbb R$ for each $i\in I$. A state consists of an assignment
$a\colon I\to\{0,1\}$ and a center $c(j)\in\mathbb R$ for each label $j\in\{0,1\}$.
The two centers may coincide.

First put $S_j=\{i\in I:a(i)=j\}$ and update both centers by

$$
c'(j)=
\begin{cases}
\displaystyle\frac{1}{|S_j|}\sum_{i\in S_j}x_i & \text{if } S_j\ne\varnothing,\\
c(j) & \text{if } S_j=\varnothing.
\end{cases}
$$

Next set $d_j(i)=|x_i-c'(j)|$. Assign every point to a nearest updated center,
switching to the other label in a tie. The fixed rule is

$$
a'(i)=
\begin{cases}
0 & \text{if } d_0(i) < d_1(i),\\
1 & \text{if } d_1(i) < d_0(i),\\
1-a(i) & \text{if } d_0(i)=d_1(i).
\end{cases}
$$

One round takes $(a,c)$ to $(a',c')$. All tie decisions use the assignment at the
start of the round. If $I$ is empty, both centers are retained and the assignment
is the empty map.

## Depends on

- [Centroid](k-means-clustering/centroid.md)
- [Nearest-center assignment](k-means-clustering/nearest.md)

## Proof depends on

## Expansion

Check that the rule deterministically selects a nearest center even when both
centers coincide. Check that an empty cluster retains its own center even when
that center is nonzero.

## Sources

The rule is defined here. The dependency pages supply the centroid and nearest-center
conventions only.
