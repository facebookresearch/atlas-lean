# Deterministic queue machine

A queue machine is a tuple $M=(Q,\Sigma,\Gamma,\#,s,\delta)$. Here $Q$ is a finite set of states with start state $s$, $\Gamma$ is a finite queue alphabet, $\Sigma\subsetneq\Gamma$ is the input alphabet, and $\#\in\Gamma\setminus\Sigma$ is the initial queue marker. The transition function is total:

$$
\delta:Q\times\Gamma\longrightarrow Q\times\Gamma^*.
$$

The second component of $\delta(q,A)$ is a finite word to append after removing the head symbol $A$; the word may be empty.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, Definitions 3.5–3.6 ([arXiv:1611.05026v3, pp. 11–12](https://arxiv.org/pdf/1611.05026v3#page=11)); the marker written as a dollar sign there is denoted by $\#$ here.
