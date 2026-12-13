# Mairson and Kfoury–Tiuryn–Urzyczyn theorem: ML type inference is DEXPTIME-complete

Deciding typability in the Hindley–Milner (Damas–Milner) polymorphic type system of core ML with `let`-polymorphism is complete for deterministic exponential time ($\mathsf{DEXPTIME}$).

**Theorem (Mairson, 1990; Kfoury, Tiuryn, and Urzyczyn, 1990).** Consider the core ML (Hindley–Milner) expression language with variables, $\lambda$-abstraction, application, and polymorphic `let`-bindings ($\mathsf{let}\ x = e_1\ \mathsf{in}\ e_2$), typed under the standard Damas–Milner rules. Deciding whether a closed expression $e$ of length $n$ is well-typed in ML is $\mathsf{DEXPTIME}$-complete (complete for $\mathsf{EXPTIME} = \bigcup_{k \ge 1} \mathsf{DTIME}(2^{n^k})$ under polynomial-time many-one reductions).

Moreover, there exist well-typed core ML expressions of syntactic size $O(n)$ whose principal type has tree representation of doubly-exponential size $\Omega(2^{2^n})$.

## Depends on

- [Expressions of the λ-calculus with let](expr.md)
- [Hindley–Milner typing](has-type.md)
- [EXPTIME-completeness](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)
- [Exponential-time membership](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/in-exptime.md)

## Proof depends on

- [Completeness of type inference for closed expressions](infer-complete.md)
- [Existence of principal type schemes](exists-is-principal-scheme.md)

## Expansion

Formalize the Hindley–Milner `let`-polymorphic typing rules ($\mathsf{let}\ x = e_1\ \mathsf{in}\ e_2$ generalizes free type variables of $e_1$ not free in the environment) and the standard $\mathsf{DTIME}(2^{n^k})$ acceptance problem for deterministic exponential-time Turing machines. Prove: (1) (**Upper bound**) Expanding nested `let`-bindings produces a simply-typed term of size at most $2^{O(n)}$, on which Robinson unification ([completeness of type inference](infer-complete.md) / [existence of principal type schemes](exists-is-principal-scheme.md)) decides typability in deterministic time $2^{O(n)}$; (2) (**Lower bound**) Follow Mairson (1990) and Kfoury–Tiuryn–Urzyczyn (1990) by encoding Boolean vectors, pairing, and $2^{n^k}$-step deterministic Turing machine transitions inside nested `let`-bindings so that a polynomial-size ML expression is typable if and only if the simulated exponential-time machine accepts.

## Sources

- H. G. Mairson, "Deciding ML typability is complete for deterministic exponential time", *Proceedings of the 17th ACM SIGPLAN–SIGACT Symposium on Principles of Programming Languages (POPL 1990)*, 382–401.
- A. J. Kfoury, J. Tiuryn, and P. Urzyczyn, "ML typability is DEXPTIME-complete", *Proceedings of CAAP 1990*, LNCS 431, Springer, 1990, 206–220 (journal version: *Information and Computation* 110(2) (1994), 312–344).
