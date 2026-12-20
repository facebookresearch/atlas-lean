# SMT-based property-directed reachability and constrained Horn clauses

Generalized property-directed reachability (GPDR and Spacer) lifts IC3 frame invariants and relative-inductiveness blocking to infinite-state transition systems and constrained Horn clauses over SMT theories, where constrained Horn clause satisfiability over linear integer arithmetic is undecidable so no sound-and-complete PDR procedure always terminates.

Given a finite system of linear or nonlinear constrained Horn clauses (CHCs) over a background theory $\mathcal{T}$ (such as linear rational/integer arithmetic or arrays), safety verification reduces to finding an interpretation of the unknown predicates satisfying all Horn clauses. SMT-based PDR maintains a monotone sequence of over-approximating formula frames $F_0, \dots, F_k$ per predicate, uses model-based projection to extract quantifier-free predecessor proof obligations from SMT models, and blocks unreachable obligations via theory-specific Craig interpolation or Farkas-lemma generalization.

## Expansion

1. **Horn encodings of safety.** The [recursive-procedure safety certificate](recursive-procedure-safety-certificate.md) gives the formula conditions for a certificate. The equivalence between transition-system safety and satisfiability of its linear constrained Horn clauses, and the corresponding equivalence for recursive procedures and nonlinear clauses, remain separate results.
2. **Arithmetic model-based projection.** The [projection definition](model-based-projection.md) gives the finite-cover condition, and the [rational test-selection rule](rational-projection-test-selection.md) specifies which Loos–Weispfenning test the model selects. The remaining steps are to specify the virtual substitutions and prove that the rational construction yields a sound quantifier-free under-approximation and finite cover; establish the real-arithmetic case by Loos–Weispfenning or model-guided Fourier–Motzkin projection; and state and prove the Cooper-style integer construction.
3. **SMT frames and theory generalization.** State the frame invariants for the SMT lifting of relative inductiveness and justify the theory-specific strengthening steps using Farkas certificates or interpolants.
4. **Undecidability and convergence.** Prove undecidability of constrained Horn clause satisfiability over linear integer arithmetic and its consequence for universal termination of sound-and-complete PDR. Separately, specify and prove the relative completeness guarantee under a bounded-width inductive-invariant hypothesis in decidable theories.

## Depends on


- [Relative inductiveness and inductive clause generalization in IC3](relative-inductiveness-and-clause-generalization.md)
- [Inductive sequence interpolants for infeasible paths](inductive-sequence-interpolants-for-paths.md)
- [Model-based projection](model-based-projection.md)

## Proof depends on


- [Relative inductiveness and inductive clause generalization in IC3](relative-inductiveness-and-clause-generalization.md)
- [IC3 decides safety of finite transition systems](../../safety-verification/ic3-decides-safety-of-finite-transition-systems.md)
- [Inductive safety certificates for recursive procedure summaries](recursive-procedure-safety-certificate.md)
- [Model-guided test selection for rational projection](rational-projection-test-selection.md)

## Sources

- K. Hoder and N. Bjørner, "Generalized property directed reachability", *SAT 2012*, LNCS 7317, Springer, 2012, pp. 157–171, <https://doi.org/10.1007/978-3-642-31612-8_13>
- N. Bjørner, A. Gurfinkel, K. McMillan, and A. Rybalchenko, "Horn clause solvers for program verification", *Fields of Logic and Computation II*, LNCS 9300, Springer, 2015, pp. 24–51, <https://doi.org/10.1007/978-3-319-23534-9_2>
- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based model checking for recursive programs", *Formal Methods in System Design* 48(3):175–205, 2016, <https://doi.org/10.1007/s10703-016-0249-4>
