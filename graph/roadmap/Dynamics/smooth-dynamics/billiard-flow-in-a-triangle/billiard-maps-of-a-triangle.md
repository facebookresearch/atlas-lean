# Billiard maps and phase measure of a triangle

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. The ambient phase space is $\mathbb{C} \times S^1$, whose points are pairs of a position and a direction.

**Phase measure.** Let $\mu$ be the product of area on $Q$ divided by the area of $Q$, seen as a measure on $\mathbb{C}$, and of the image of
$d\theta / 2\pi$ on $[0, 2\pi)$ under $\theta \mapsto e^{i\theta}$. It is a probability measure on $\mathbb{C} \times S^1$.

**Billiard maps.** For $t \in \mathbb{R}$ the billiard map $B_t \colon \mathbb{C} \times S^1 \to \mathbb{C} \times S^1$ is defined as follows. If
$(z, d)$ has a [regular chain](billiard-chain-in-a-triangle.md) $(t_n, p_n, j_n, d_n)_{n \in \mathbb{Z}}$, then

$$B_t(z, d) = (p_n + (t - t_n) d_n, \; d_n) \qquad \text{for the } n \text{ with } t_n \le t < t_{n+1}.$$

If $(z, d)$ has no regular chain, then $B_t(z, d) = (z, d)$ for every $t$.

The regular chain of $(z, d)$ is [unique](uniqueness-of-regular-chains.md) when it exists, so $B_t$ is well defined. At a collision time the
state is the collision point with the outgoing direction. For a point with a regular chain, $B_0(z, d) = (z, d)$ as $t_0 < 0 < t_1$.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)
- [A phase point has at most one regular billiard chain](uniqueness-of-regular-chains.md), for the well-definedness

## Expansion

A good expansion starts by checking the measure $\mu$ and the maps $B_t$ against the setting on the [ergodicity page](../ergodicity-of-irrational-triangle-billiards.md):
the normalization of the area and of the angle, the state at a collision time, and the value at a point without a regular chain. The measure and the maps may then get a page
each.

## Sources

The measure and the maps are those of the setting on the [ergodicity page](../ergodicity-of-irrational-triangle-billiards.md), written out here.

- OpenAI, work on billiards in triangles (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
