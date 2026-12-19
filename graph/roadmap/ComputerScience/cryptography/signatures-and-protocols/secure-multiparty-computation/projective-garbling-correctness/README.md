# Projective garbling correctness

For a binary Boolean circuit, take a finite nonempty key space and sample the wire coins uniformly. If decrypting with the encryption keys recovers the encrypted label, then every supported four-row garbling decodes to the clear circuit’s designated outputs on every input.

## Idea

Follow a single wire. Its active label carries a pointer, not necessarily the bit on that wire. At a gate, the two active pointers select the row whose decryption gives the label for the clear gate result. This keeps the same correspondence at every wire, even when a later gate reads a wire twice. At each output the decoder cancels the wire’s pointer mask to recover its clear bit.

## Statements

- [Correctness of Yao's four-row construction](yao-correct.md)
- [Garbling data](garbling.md)
- [Projective selection](select.md)
- [Projective garbling scheme](scheme.md)
- [Perfect functional correctness of a projective garbling scheme](correct.md)
- [Binary circuit basis](binary-basis.md)
- [Clear binary gate interpretation](clear-eval.md)
- [Wire coins](wire-coins.md)
- [Wire labels with complementary pointers](label.md)
- [Dual-key row cipher](row-cipher.md)
- [Four ciphertext rows](table.md)
- [Point-and-permute gate construction](garble-gate.md)
- [Point-and-permute gate evaluation](eval-gate.md)
- [Selected-row correctness](eval-gate-garble-gate.md)
- [Garbling a straight-line program](garble-program.md)
- [Active-label invariant](trace-garble-program.md)
- [Garbling with fixed wire coins](from-coins.md)
- [Support of four-row garbling](mem-support-yao-iff.md)
