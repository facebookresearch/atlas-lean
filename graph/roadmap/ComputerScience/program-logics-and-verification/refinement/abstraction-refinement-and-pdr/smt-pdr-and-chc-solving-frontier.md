# SMT-based property-directed reachability and constrained Horn clauses

Generalized property-directed reachability (GPDR and Spacer) lifts IC3 frame invariants and relative-inductiveness blocking to infinite-state transition systems and constrained Horn clauses over SMT theories, where constrained Horn clause satisfiability over linear integer arithmetic is undecidable so no sound-and-complete PDR procedure always terminates.

Given a finite system of linear or nonlinear constrained Horn clauses (CHCs) over a background theory $\mathcal{T}$ (such as linear rational/integer arithmetic or arrays), safety verification reduces to finding an interpretation of the unknown predicates satisfying all Horn clauses. SMT-based PDR maintains a monotone sequence of over-approximating formula frames $F_0, \dots, F_k$ per predicate, uses model-based projection to extract quantifier-free predecessor proof obligations from SMT models, and blocks unreachable obligations via theory-specific Craig interpolation or Farkas-lemma generalization.

## Expansion

1. **Horn encodings of safety.** State and prove the equivalence between recursive-procedure safety and satisfiability of the corresponding nonlinear constrained Horn clauses.
2. **Arithmetic model-based projection.** Specify and prove the real-arithmetic construction by Loos–Weispfenning or model-guided Fourier–Motzkin projection.
3. **SMT frames and theory generalization.** State the frame invariants for the SMT lifting of relative inductiveness and justify the theory-specific strengthening steps using Farkas certificates or interpolants.
4. **Undecidability and convergence.** Prove undecidability of constrained Horn clause satisfiability over linear integer arithmetic and its consequence for universal termination of sound-and-complete PDR. Separately, specify and prove the relative completeness guarantee under a bounded-width inductive-invariant hypothesis in decidable theories.

## Depends on


- [Relative inductiveness and inductive clause generalization in IC3](relative-inductiveness-and-clause-generalization.md)
- [Inductive sequence interpolants for infeasible paths](inductive-sequence-interpolants-for-paths.md)
- [Model-based projection](model-based-projection.md)

## Proof depends on


- [Relative inductiveness and inductive clause generalization in IC3](relative-inductiveness-and-clause-generalization.md)
- [IC3 decides safety of finite transition systems](../../safety-verification/ic3-decides-safety-of-finite-transition-systems.md)
- [Transition-system safety as linear constrained Horn satisfiability](safety-as-linear-horn-clauses.md)
- [Inductive safety certificates for recursive procedure summaries](recursive-procedure-safety-certificate.md)
- [Rational model-based projection by virtual substitution](rational-projection-by-virtual-substitution.md)
- [Integer model-based projection by Cooper substitution](integer-projection-by-cooper-substitution.md)

## Sources

- K. Hoder and N. Bjørner, "Generalized property directed reachability", *SAT 2012*, LNCS 7317, Springer, 2012, pp. 157–171, <https://doi.org/10.1007/978-3-642-31612-8_13>
- N. Bjørner, A. Gurfinkel, K. McMillan, and A. Rybalchenko, "Horn clause solvers for program verification", *Fields of Logic and Computation II*, LNCS 9300, Springer, 2015, pp. 24–51, <https://doi.org/10.1007/978-3-319-23534-9_2>
- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based model checking for recursive programs", *Formal Methods in System Design* 48(3):175–205, 2016, <https://doi.org/10.1007/s10703-016-0249-4>
