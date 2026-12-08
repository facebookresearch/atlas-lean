# Passive form and linear-size verification conditions

Translating imperative programs with procedures and invariants into a guarded-command intermediate verification language and passifying assignments yields sound and complete verification conditions linear in the control-flow graph size.

## Expansion

Break into guarded-command / Boogie-style operational semantics, procedure call desugaring via requires/ensures/modifies frames, single-assignment passification soundness, and Flanagan–Saxe / Barnett–Leino linear-size weakest-precondition VC generation.

## Sources

- K. Rustan M. Leino, *Program Proofs*, MIT Press, 2023.
- Mike Barnett and K. Rustan M. Leino, Weakest-precondition of unstructured programs, *Proceedings of PASTE 2005*, pp. 82–87.
