# Session type encoding a queue word

Let $\Gamma$ be the queue alphabet of a queue machine. Use its symbols as session labels. For a finite queue word $w\in\Gamma^*$, its session type $D(w)$ is defined by

$$
\begin{aligned}
D(\varepsilon)&=\mu t.\,\oplus\{A:\&\{A:t\}\}_{A\in\Gamma},\\
D(Aw)&=\&\{A:D(w)\}\qquad(A\in\Gamma).
\end{aligned}
$$

Thus the stored symbols occur as singleton inputs in head-to-tail order. The encoding of the empty queue is not $\mathbf{end}$: after unfolding, it selects a queue symbol and then branches on that same symbol.

## Depends on

- [Deterministic queue machine](queue-machine.md)
- [Binary session syntax and asynchronous subtyping](../asynchronous-subtyping-of-binary-session-types.md)

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, Definition 3.7 ([arXiv:1611.05026v3, pp. 12–13](https://arxiv.org/pdf/1611.05026v3#page=12)).
