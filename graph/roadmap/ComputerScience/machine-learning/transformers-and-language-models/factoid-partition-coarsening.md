# Coarsening a distribution by a partition

Let $Y$ be a nonempty finite set, $p$ a probability mass function on $Y$, and $\Pi$ a partition of $Y$ into nonempty blocks. The coarsening $p^\Pi$ is the probability mass function obtained by spreading each block's mass equally over its elements. For each $B\in\Pi$ and $y\in B$, set

$$
p^\Pi(y)=\frac{\sum_{z\in B}p(z)}{|B|}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. T. Kalai and S. S. Vempala, *Calibrated Language Models Must Hallucinate*, STOC 2024, arXiv:2311.14648v3, §3.2, Definition 1, p. 8.
