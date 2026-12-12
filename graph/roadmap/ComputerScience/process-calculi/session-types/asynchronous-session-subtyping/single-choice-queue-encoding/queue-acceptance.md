# Queue-machine acceptance by empty queue

Let $M=(Q,\Sigma,\Gamma,\#,s,\delta)$ be a deterministic queue machine. A configuration $(p,w)$ consists of a state $p\in Q$ and a word $w\in\Gamma^*$, with its head at the left. The steps are exactly

$$
(p,A\alpha)\longrightarrow_M(q,\alpha\beta)
\qquad\text{when }\delta(p,A)=(q,\beta),
$$

where $A\in\Gamma$ and $\alpha,\beta\in\Gamma^*$. There is no step from an empty queue. For $x\in\Sigma^*$, including the empty input, $M$ **accepts** $x$ if there exists $q\in Q$ such that $(s,x\#)\longrightarrow_M^*(q,\varepsilon)$. Here $\varepsilon$ is the empty word and $\longrightarrow_M^*$ is the reflexive transitive closure of a step. No final state is designated.

## Depends on

- [Deterministic queue machine](queue-machine.md)

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, Definition 3.6 ([arXiv:1611.05026v3, pp. 11–12](https://arxiv.org/pdf/1611.05026v3#page=11)).
