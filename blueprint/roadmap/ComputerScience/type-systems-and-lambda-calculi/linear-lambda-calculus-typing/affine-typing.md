# Affine typing

The rules of the linear judgment `Typing`, plus weakening, which drops
unused hypotheses. Multiplicative premises split the context and the components of an additive
pair share it, so a term may contain several syntactic occurrences of one variable, as in the
lazy pair `⟨x, x⟩`. The binder rules quantify over all names outside a finite set; when names are
exhausted (for example with a single name) that premise can be vacuous.
