# SMT-based property-directed reachability and constrained Horn clauses

Generalized property-directed reachability (GPDR and Spacer) lifts IC3 frame invariants and relative-inductiveness blocking to infinite-state transition systems and constrained Horn clauses over SMT theories, where constrained Horn clause satisfiability over linear integer arithmetic is undecidable so no sound-and-complete PDR procedure always terminates.

Given a finite system of linear or nonlinear constrained Horn clauses (CHCs) over a background theory $\mathcal{T}$ (such as linear rational/integer arithmetic or arrays), safety verification reduces to finding an interpretation of the unknown predicates satisfying all Horn clauses. SMT-based PDR maintains a monotone sequence of over-approximating formula frames $F_0, \dots, F_k$ per predicate, uses model-based projection to extract quantifier-free predecessor proof obligations from SMT models, and blocks unreachable obligations via theory-specific Craig interpolation or Farkas-lemma generalization.

## Expansion

A complete expansion splits this frontier umbrella into:

1. **Constrained Horn clause encoding of safety and procedural programs** (Bjørner–Gurfinkel–McMillan–Rybalchenko 2015): equivalence between safety of transition systems (and recursive procedures) and satisfiability of linear (respectively nonlinear) CHCs.
2. **Model-based projection (MBP)** (Komuravelli–Gurfinkel–Chaki 2014/2016): sound quantifier-free under-approximation of existential predecessor formulas in linear real arithmetic (Loos–Weispfenning / Fourier–Motzkin projection guided by a model) and linear integer arithmetic (Cooper-style projection).
3. **SMT frame invariants and theory generalization** (Hoder–Bjørner 2012): lifting relative inductiveness to SMT formulas and Farkas/interpolant-based lemma strengthening.
4. **Undecidability and convergence barriers**: undecidability of CHC satisfiability over linear integer arithmetic (preventing universal termination of any sound-and-complete PDR variant), versus relative completeness modulo bounded-width inductive invariants in decidable theories.

## Depends on

- [Relative inductiveness and inductive clause generalization in IC3](relative-inductiveness-and-clause-generalization.md)
- [Inductive sequence interpolants for infeasible paths](inductive-sequence-interpolants-for-paths.md)

## Proof depends on

- [Relative inductiveness and inductive clause generalization in IC3](relative-inductiveness-and-clause-generalization.md)
- [IC3 decides safety of finite transition systems](../../safety-verification/ic3-decides-safety-of-finite-transition-systems.md)

## Sources

- K. Hoder and N. Bjørner, "Generalized property directed reachability", *SAT 2012*, LNCS 7317, Springer, 2012, pp. 157–171, <https://doi.org/10.1007/978-3-642-31612-8_13>
- N. Bjørner, A. Gurfinkel, K. McMillan, and A. Rybalchenko, "Horn clause solvers for program verification", *Fields of Logic and Computation II*, LNCS 9300, Springer, 2015, pp. 24–51, <https://doi.org/10.1007/978-3-319-23506-6_4>
- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based model checking for recursive programs", *Formal Methods in System Design* 48(3):175–205, 2016, <https://doi.org/10.1007/s10703-016-0249-4>
