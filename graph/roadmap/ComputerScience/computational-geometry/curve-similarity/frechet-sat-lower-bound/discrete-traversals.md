# Discrete Fréchet distance with simultaneous steps

Let $P=(p_1,\ldots,p_n)$ and $Q=(q_1,\ldots,q_m)$ be nonempty sequences of points in Euclidean space. A discrete traversal is a finite path of index pairs from $(1,1)$ to $(n,m)$ in which each step adds $(1,0)$, $(0,1)$ or $(1,1)$. In particular, both walkers may advance at the same time. The width of a path $W$ is the largest Euclidean distance between a pair of vertices it visits. The discrete Fréchet distance in this convention is

$$
d_{dF}(P,Q)=\min_W\;\max_{(i,j)\in W}\|p_i-q_j\|.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §2, “Variants of the Fréchet distance” (discrete traversals).
