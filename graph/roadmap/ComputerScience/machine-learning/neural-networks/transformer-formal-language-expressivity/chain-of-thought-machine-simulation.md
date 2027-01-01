# Simulation of polynomially bounded multi-tape runs by a decoder

Theorem 2 concerns a deterministic multi-tape machine $M$ running for at
most $t(n)$ steps on inputs of length $1+n$, with $t$ polynomially bounded.
Let $x$ be a word of length $n$. The target is a decoder that reads a
beginning marker followed by $x$. Its $t(n)$ simulation steps precede
$|M(x)|$ output steps, one per symbol of $M(x)$. The decoder has fixed
depth, log precision, projected pre-norm and strict causal saturated
attention. Positional encodings are optional; footnote 8
allows detection of position zero in place of the marker.

## Expansion

1. Use the recognition clock for the exact count $t(n)$ and the run-wide
   precision $p(n)$. For $k$ work tapes, state set $Q$ with initial state
   $q_0$ and tape alphabet $\Gamma$ with blank $b$, define the transition
   records of Theorem 2 as elements of
   $Q\times\Gamma^{k+1}\times\{0,\pm1\}^{k+2}$ recording the state
   entered, the symbols written and the head moves, with initial record
   $\langle q_0,b^{k+1},0^{k+2}\rangle$ (§3.3 and Appendix B).
   Align the marked input with Appendix B: all heads start at zero,
   the input word starts at zero, and the remaining cells are blank.
   Resolve the length convention for $M(x)$ and justify padding to the
   clock count in case of early halting, including zero transitions.
2. Reconstruct head positions from the transition records. Establish
   in-range lookup (Appendix D, Lemma 4) and supply a separate blank test
   for positions outside the input. Address the failure of the backward
   direction of Lemma 3 when a non-input key matches the query.
3. For each work or output tape, key a write by the head position **before**
   the recorded move and query at the position to be read. Prove retrieval
   of the latest earlier write or a blank for an unwritten cell. Bound the
   score gap against every competing index, using the tie-breaking term
   at each candidate's own index, not the query index (Appendix E,
   Lemmas 6 to 10). Verify that all required comparisons survive rounding
   at $p(n)$ and the simulation of multi-pre-norm by projected pre-norm.
4. Recover the output from the final output head to the right, stopping
   before the first blank. Separate the binary decision case of Corollary
   2.1, $\mathsf{TIME}(t(n))\subseteq\mathsf{CoT}(t(n))$, from the
   transduction. On binary inputs the machine's first output symbol is
   the decision bit (Appendix B). Match this convention to a one-bit
   decision output, and $O(t(n))$ machine time to the decoding count.

## Depends on

- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [Projected pre-norm](projected-pre-norm.md)
- [Time-bounded multi-tape machine](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Deterministic time classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

- [Multi-pre-norm](multi-pre-norm.md)
- [Simulating multi-pre-norm with projected pre-norm](multi-pre-norm-simulation.md)
- [Layer-norm hash of two real numbers](layer-norm-hash.md)
- [Positive rescaling in a layer-norm hash](layer-norm-hash-scaling.md)
- [Equality test by the inner product of layer-norm hashes](layer-norm-hash-equality.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §1.1, pp. 2 and 3; §§2.1 and 2.2, pp. 4 and 5; footnote 8, p. 6; §3.3, Theorem 2 and Corollary 2.1, pp. 7 and 8; Appendices B, D and E, pp. 13 to 17.
