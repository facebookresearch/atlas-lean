# Regular language recognition with linear intermediate generation

The target of Theorem 1 is a decoder for each regular language $L$ over a
finite alphabet. For a word $x$ of length $n$, its input is a beginning
marker at position zero followed by $x$. The stated count is $n+1$
decoding steps. The fixed-depth log-precision decoder uses projected
pre-norm and saturated attention with a strict causal mask. The result
covers both choices of whether to include positional encodings.
Footnotes 7 and 8 also discuss relaxing
strict masking and replacing the marker by detection of position zero.

## Expansion

1. Give the state-token encoding for a deterministic finite automaton with
   finite state set $Q$, initial state $q_0$, transition map from a state
   and an input letter to a state, and accepting set $F\subseteq Q$.
   Distinguish state tokens from input letters and the marker.
2. Verify the indexing in the proof: the intermediate sequence runs from
   $q_0$ through the state $q_n$ after all letters, and the next prediction
   tests $q_n\in F$. Use the recognition clock with $t(n)=n+1$ and one
   precision $p(n)$ for the run, including $n=0$ and the first empty row.
3. Supply the missing proof prerequisites for §3.2. The selector must
   preserve the signed coordinates of the chosen position hash despite
   the rectified linear unit (ReLU) clipping negative entries. Verify
   the resulting score margins against all competing positions after
   rounding at $p(n)$, and justify the simulation of multi-pre-norm by
   projected pre-norm at that precision.

## Depends on

- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [Projected pre-norm](projected-pre-norm.md)

## Proof depends on

- [Multi-pre-norm](multi-pre-norm.md)
- [Simulating multi-pre-norm with projected pre-norm](multi-pre-norm-simulation.md)
- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Layer-norm hash of two real numbers](layer-norm-hash.md)
- [Equality test by the inner product of layer-norm hashes](layer-norm-hash-equality.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §§2.1 and 2.2, pp. 4 and 5; §3.2, Theorem 1, proof and footnotes 7 and 8, pp. 6 and 7.
