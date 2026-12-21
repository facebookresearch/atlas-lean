# Timed big-step semantics of IMP with integer states

The existing relation
`BigStep c s p t` is closed under the seven timed execution rules and is contained in every
relation closed under those rules. Thus it is the least such relation, describing terminating
execution from `s : String → Int` to `t : String → Int` in `p : Nat` time units.

The imported `AExp`, `BExp`, `Cmd`, `AExp.eval`, and `BExp.eval` fix the language: integer
constants, string variables, addition, multiplication and floor division (`Int.fdiv`, zero
at divisor zero); Boolean constants, negation, conjunction and strict less-than (`BExp.lt`);
skip, assignment, sequence, conditional and while. Skip and assignment cost one unit,
sequence adds costs, each conditional adds one guard unit, a false while guard costs one
unit, and a true while guard costs one plus the body and remaining loop costs.
No universal termination is asserted.

## Sources

- M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory", TACAS 2018, Section 2, <https://doi.org/10.1007/978-3-319-89960-2_9>; "Hoare Logics for Time Bounds", Archive of Formal Proofs, 2018, theory document of February 6, 2026, Sections 1.1, 1.2, 2 and 3.1 (`big_step_t`), <https://www.isa-afp.org/entries/Hoare_Time.html>.
