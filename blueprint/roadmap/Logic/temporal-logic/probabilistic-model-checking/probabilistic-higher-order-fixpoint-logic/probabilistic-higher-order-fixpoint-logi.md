# Probabilistic Higher Order Fixpoint Logic

Probabilistic higher-order fixpoint logic (PHFL): for every finite labeled Markov chain
whose atomic propositions are closed under negation, supply the quantitative interpretation
of its intrinsically well-typed formulas satisfying every clause of `Semantics`.
`DTMC` supplies the initial state and normalized transition PMFs; finiteness is explicit and
nonemptiness follows from the initial state. `Ty.order` and `Formula.order` specify type and
formula order, `MuPFormula` is the order-zero probabilistic μ-calculus, and `ofMuFormula`
reuses the modal μ-calculus syntax. `Semantics.satisfies` specifies closed ground satisfaction;
`ModelCheckingInput.problem` specifies model checking from finite rational and Boolean tables.
Arrow domains are complete lattices of monotone functions; no continuity is required.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", Logical Methods in Computer Science 17(4), 2021, paper 15, Definition 2.1, Sections 2.2–2.3, Theorem 2.9 and Definition 3.1; arXiv:2011.14303v4, https://arxiv.org/abs/2011.14303v4 and https://doi.org/10.46298/lmcs-17(4:15)2021.
