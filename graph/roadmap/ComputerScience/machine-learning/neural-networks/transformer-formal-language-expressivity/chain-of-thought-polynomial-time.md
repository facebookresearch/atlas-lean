# Polynomial intermediate generation and polynomial time

The characterization in §1.1 concerns a union over polynomial step
budgets, not equality for each fixed exponent. Its target is

$$
\mathsf{CoT}(\operatorname{poly}(n))=\mathsf P,
$$

where $n$ is input length and $\mathsf P$ is polynomial time on
deterministic multi-tape machines. The decoder budgets are $t(n)=O(n^c)$
for some positive integer $c$. In both directions use the recognition
clock for the exact count and precision, with no length advice. The
common architecture has log precision, projected pre-norm and saturated
attention under a strict causal mask.

## Expansion

Match the time simulation of Theorem 3 and the reverse simulation of
Corollary 2.1 on binary words with a beginning marker and a separate
answer token. Verify the arithmetic costs for the upper bound and exhibit
an admissible clock and precision for the lower bound, including runs
that halt before the chosen polynomial count.

## Depends on

- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [Projected pre-norm](projected-pre-norm.md)
- [Deterministic time classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Polynomial time on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

- [Time bound for chain-of-thought recognition](chain-of-thought-time-bound.md)
- [Simulation of polynomially bounded multi-tape runs by a decoder](chain-of-thought-machine-simulation.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §1.1, pp. 2 and 3, especially Polynomial Steps; §3.3, Corollary 2.1, p. 8; §4, Theorem 3, pp. 8 and 9.
