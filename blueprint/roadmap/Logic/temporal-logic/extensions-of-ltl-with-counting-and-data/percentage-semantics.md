# LTL with percentage operators over finite words

For a countably infinite alphabet,
supply position satisfaction with the atom, Boolean, inclusive-finally, majority-in-the-past,
exactly-half-in-the-past, and most-frequent-letter clauses in `SemanticsLaws`.
Counts exclude the current position; Half is stated as `2 #φ(i) = i`, so it never holds at
odd positions.
The zero-position, parity, and two-majorities identities are included.

`InFragment Atom none` is LTL_F; `InFragment Atom (some op)` adds only the chosen operator,
with arbitrary nesting. The ambient syntax reuses `Cslib.LTL.Formula`; its other constructors
are excluded by `InFragment`. The existing `Formula.always` is negated finally of negation.
`WordSatisfies` evaluates at zero, `Satisfiable` asks for a nonempty finite word, and
`ModelChecking` asks for some initialized finite trace of a `ValidKripke` structure.
Kripke structures reuse `Cslib.KripkeStructure` with finite states, total transitions, and
finite labels; no nonemptiness of the initial-state set is imposed.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", FoSSaCS 2021, pp. 82–101, doi:10.1007/978-3-030-71995-1_5; arXiv:2007.01233v4, Section 2. https://arxiv.org/abs/2007.01233v4
