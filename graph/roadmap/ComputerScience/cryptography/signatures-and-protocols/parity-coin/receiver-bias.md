# A polynomial-size receiver has negligible bias toward a chosen coin

Assume a family of functions on binary words has the property that every polynomial-size inverter family succeeds only with negligible probability (Arora and Barak assume bijectivity and polynomial-size forward circuits; dropping both hypotheses is derived here). Then for every
polynomial-size receiver and either target (even chosen separately at each width), its excess
probability above one half of obtaining that target with an honest sender is negligible. The
associated parity predictor adds at most one NOT gate; an empty reply is not a successful toss.

## Sources

- Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202, and Theorem 10.14, p. 197, <https://theory.cs.princeton.edu/complexity/book.pdf>. This composes the source's coin protocol with hard-core parity security in the nonuniform gate-list model; no concrete inversion-time exponent or fairness conditioned on completion is asserted.
