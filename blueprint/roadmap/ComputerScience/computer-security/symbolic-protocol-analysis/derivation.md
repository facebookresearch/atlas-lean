# Derivation

Finite proof-tree deduction: every leaf is a knowledge term, and internal nodes
are substitution instances of rules with nonempty premise lists.
For terms with variables, take `A = Name ⊕ X` and `onName = Sum.inl`;
rule variables may then be replaced by terms containing variables from `X`.
