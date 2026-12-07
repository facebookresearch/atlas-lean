# Word system to single equation wanted

Over a finite alphabet with distinct letters `a` and `b`, every finite system
has exactly the same solutions as `WordEq.combineSystem a b es`, including substitutions
with empty images. Its sides are respectively
`L₁ a ⋯ Lₖ a R₁ ⋯ Rₖ L₁ b ⋯ Lₖ b` and
`R₁ a ⋯ Rₖ a L₁ ⋯ Lₖ R₁ b ⋯ Rₖ b`; the empty system gives `ε = ε`.

The construction is polynomial-time computable by a finite multi-stack Turing
machine under `encodeSystem` and `encodeEquation`. For this computational clause,
variables have binary natural-number names; every finite system over an arbitrary
variable set can be represented by naming its finitely many occurring variables.
Alphabet letters are tokens in the fixed finite alphabet `Fin 6 ⊕ A`.

## Sources

- V. Diekert, "Makanin's Algorithm for Solving Word Equations with Regular Constraints", Report 1998/02, Universität Stuttgart (1998), Proposition 2.9, Section 2.4; M. Lothaire, *Algebraic Combinatorics on Words* (2002), Chapter 12, https://doi.org/10.1017/CBO9781107326019.013; A. Saarela, "Hardness Results for Constant-Free Pattern Languages and Word Equations", ICALP 2020, Section 2, https://doi.org/10.4230/LIPIcs.ICALP.2020.140.
