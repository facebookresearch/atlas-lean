# Finite global satisfiability over Γ₂ is undecidable

**Corollary (Michaliszyn, Otop and Witkowski).** The finite global satisfiability problem $\mathcal K_{\Gamma_2}$-FINSAT for unimodal formulas is undecidable, with the universal frame sentence $\Gamma_2$ fixed.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The square-torus domino problem is undecidable](square-torus-domino-problem-is-undecidable.md)
- [Square-torus tilings and finite Γ₂-models](square-torus-tiling-iff-finite-gamma-two-model.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

The source reduces the square-torus domino problem to $\mathcal K_{\Gamma_2}$-FINSAT by constructing $\tau_2\wedge\lambda^{\mathcal D}$ from the input system $\mathcal D$. The finite-model equivalence says exactly that this formula is a yes-instance if and only if the domino system tiles some square torus.

## Expansion

The remaining proof prerequisite is the computable construction of $\tau_2\wedge\lambda^{\mathcal D}$ from an encoded finite domino system $\mathcal D$, with encodings of finite domino systems and unimodal formulas for the mapping reduction.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §5.2, Corollary 10 (p. 152), using Lemma 9 (pp. 150–152) and Theorem 4(ii) (§2.1, p. 144).
