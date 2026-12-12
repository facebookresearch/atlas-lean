# Continuous Fréchet traversals with pauses

For two polygonal curves $P:I\to\mathbb R^d$ and $Q:J\to\mathbb R^d$ on closed parameter intervals, a continuous traversal is a pair of continuous nondecreasing surjections $\alpha:[0,1]\to I$ and $\beta:[0,1]\to J$. Either walker can pause but neither can skip a point or move backwards. The width of the traversal is

$$
\max_{0\le t\le 1}\|P(\alpha(t))-Q(\beta(t))\|.
$$

Write $d_F(P,Q)$ for the infimum of these widths over all such pairs. A polygonal curve follows the straight segments between successive vertices in their given order.

## Depends on

- [Polygonal curves](../frechet-distance-of-curves.md)

## Proof depends on

None.

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §2, “Preliminaries” and “Variants of the Fréchet distance” (polygonal curves and continuous traversals).
