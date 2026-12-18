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

1. Define the transition-record tokens of the proof of Theorem 2, elements
   of $Q\times\Gamma^{k+1}\times\{0,\pm1\}^{k+2}$ recording the state
   entered, the symbols written and the head moves, with initial record
   $\langle q_0,b^{k+1},0^{k+2}\rangle$ (§3.3 and Appendix B).
   Align the marked input with Appendix B: the machine starts all heads at
   zero, with the first input symbol at zero and blanks outside the word
   and on the other tapes. Resolve the length convention for $M(x)$ and
   specify how to handle early halting, including zero transitions.
2. Reconstruct head positions from the transition tokens. Establish both
   input lookup (Appendix D, Lemma 4, for in-range positions) and blank
   detection, then retrieval of the most recent write to a work or output
   cell (Appendix E, Lemmas 6 and 7). Check the tie-breaking term of
   Appendix E, with the score gap of Lemma 8, against competing scores at
   different positions and at log precision.
3. Recover the output from the final output head to the right, stopping
   before the first blank. Separate the binary decision case of Corollary
   2.1, $\mathsf{TIME}(t(n))\subseteq\mathsf{CoT}(t(n))$, from the
   transduction. On binary inputs the machine's first output symbol is
   the decision bit (Appendix B). Match this convention to a one-bit
   decision output, and $O(t(n))$ machine time to the decoding count.

## Depends on

- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [Projected pre-norm](projected-pre-norm.md)
- [Time-bounded multi-tape machine](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Deterministic time classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

- [Multi-pre-norm](multi-pre-norm.md)
- [Layer-norm hash of two real numbers](layer-norm-hash.md)
- [Positive rescaling in a layer-norm hash](layer-norm-hash-scaling.md)
- [Equality test by the inner product of layer-norm hashes](layer-norm-hash-equality.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §1.1, pp. 2 and 3; §§2.1 and 2.2, pp. 4 and 5; footnote 8, p. 6; §3.3, Theorem 2 and Corollary 2.1, pp. 7 and 8; Appendices B, D and E, pp. 13 to 17.
