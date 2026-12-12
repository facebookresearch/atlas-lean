# Close points on two assignment gadgets

Choose one assignment gadget on each side of Bringmann's construction. Match the two starts, and match their clause vertices by clause index. For a position $p$ on one gadget, let $\operatorname{sym}(p)$ be the position at the same fraction of the corresponding segment on the other gadget. Positions refer to occurrences along the polygonal curve, not just to coordinates in the plane.

If positions $p_1,p_2$ on the respective gadgets have Euclidean distance at most $1.001$, then

$$
\|p_2-\operatorname{sym}(p_1)\|\le 1/9
\quad\text{and}\quad
\|p_1-\operatorname{sym}(p_2)\|\le 1/9.
$$

These bounds are Euclidean distances, not lengths along a gadget.

## Depends on

- [The two curves encoding a CNF formula](split-assignment-curves.md)

## Proof depends on

None.

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §3.2, the definition of the symmetric point and Lemma 3.6.
