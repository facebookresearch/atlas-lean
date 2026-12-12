# Continuous Fréchet distance is at most discrete Fréchet distance

Let $P$ and $Q$ be nonempty polygonal curves in Euclidean space. Let $d_F$ take the infimum of widths of continuous, forward traversals that allow pauses. Let $d_{dF}$ minimize the maximum vertex distance over discrete traversals that advance one or both indices one step at a time. Then

$$
d_F(P,Q)\le d_{dF}(P,Q).
$$

## Depends on

- [Continuous Fréchet traversals with pauses](continuous-traversals.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-traversals.md)

## Proof depends on

None.

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §2, “Variants of the Fréchet distance” (the inequality, credited there to T. Eiter and H. Mannila); §3.2, Lemma 3.9 (its use in the reduction).
