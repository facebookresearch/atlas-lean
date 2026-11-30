# Boolean circuits

Straight-line Boolean circuits over the gates NOT, AND and OR, how appending a gate changes their outputs, values and depths, and Boolean formulas with their evaluation, substitution, depth and size.
Boolean circuits as straight-line programs over a gate signature, and circuits with gate delays: the arrival times of their outputs and the contamination delays that bound when an output can first change.

- [Boolean gates](boolean-gate.md)
- [Boolean signature](boolean-signature.md)
- [Boolean interpretation](boolean-interpretation.md)
- [Boolean NOT](boolean-interpretation-not.md)
- [Boolean AND as a left fold](boolean-interpretation-and.md)
- [Boolean OR as a left fold](boolean-interpretation-or.md)
- [Appending a gate to a straight-line circuit](snoc-line.md)
- [Program of a circuit with an appended gate](program-snoc-line.md)
- [Appending a gate adds one gate](size-snoc-line.md)
- [Appending a gate keeps the earlier output wires](outputs-snoc-line-cast-succ.md)
- [The new last output is the appended gate](outputs-snoc-line-last.md)
- [Appending a gate keeps the earlier output values](eval-snoc-line-cast-succ.md)
- [Value of an appended gate](eval-snoc-line-last.md)
- [Appending a gate keeps the earlier output depths](output-depths-snoc-line-cast-succ.md)
- [Depth of an appended gate](output-depths-snoc-line-last.md)
- [Boolean formulas: substitution, depth and size](boolean-formulas-substitution-depth-and-size/README.md)
- [Arrival times of a circuit with gate delays](arrival-times-of-a-circuit-with-gate-delays/README.md)
- [Contamination delays and hold-time certificates](contamination-delays-and-hold-time-certificates/README.md)
