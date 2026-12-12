# The query iterate on real amplitudes

Let $N=2^n$ for a nonnegative integer $n$, let $x\in\{0,1\}^N$, and mark the indices
$M=\{i:x_i=1\}$. Write $G_x$ for the one-query Grover iterate. For any real amplitude
vector $v=(v_i)_{i=0}^{N-1}$, set $w_i=(-1)^{x_i}v_i$ and let $\bar w$ be the arithmetic
mean of the $w_i$. On the real vectors inside the complex register, the circuit acts as
the real Grover step: it negates the marked amplitudes and then inverts about the **new** mean,

$$
(G_xv)_i=2\bar w-w_i,\qquad \bar w=\frac1N\sum_{j=0}^{N-1}w_j.
$$

When $0<|M|<N$, this action preserves the real plane of vectors constant on $M$ and on
its complement. Its two axes are the normalized uniform superpositions on those sets.
Within the plane the oracle reflects through the unmarked axis and the diffusion reflects
through the uniform state on all indices.

## Depends on

- [The one-query Grover iterate](one-query-iterate.md)
- [Grover step](../grover-step.md)
- [Inversion about the mean](../diffusion.md)
- [Symmetric amplitude vector](../symmetric-amplitude.md)
- [Uniform amplitude vector](../uniform-amplitude.md)

## Proof depends on

- [The phase query on real amplitude vectors](../../quantum-query-lower-bounds/uncontrolled-phase-oracle-mul-vec-of-rea.md)
- [The Hadamard transform is an involution](../../deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard-mul-self.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §7.2, pp. 54–55: the two reflections on the good–bad plane and the diffusion matrix $(2/N)J-I$, where $J$ is the all-ones matrix.
- L. K. Grover, “A fast quantum mechanical algorithm for database search,” *STOC* (1996), 212–219; [arXiv:quant-ph/9605043v3](https://arxiv.org/pdf/quant-ph/9605043v3), §§3–4, for the diffusion transform on an arbitrary amplitude vector.
