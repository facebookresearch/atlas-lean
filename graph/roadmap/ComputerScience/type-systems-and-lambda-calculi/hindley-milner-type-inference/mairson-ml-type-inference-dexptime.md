# Mairson and Kfoury–Tiuryn–Urzyczyn theorem: DEXPTIME-completeness of ML type inference

Although Hindley–Milner type inference (Algorithm W) runs quickly on typical programs, deciding typability in core ML with `let`-polymorphism is $\mathsf{DEXPTIME}$-complete in the worst case because nested `let`-bindings can force exponentially large principal types.

**Theorem (Mairson, 1990; Kfoury, Tiuryn, and Urzyczyn, 1990).** Deciding whether a closed expression $e$ of core ML (the simply typed $\lambda$-calculus extended with Hindley–Milner `let`-polymorphism) is typable is complete for deterministic exponential time ($\mathsf{DEXPTIME} = \bigcup_{c > 0} \mathsf{DTIME}(2^{n^c})$) under polynomial-time (in fact, logspace) many-one reductions.

Moreover, there exist families of typable ML expressions of linear size $O(n)$ whose smallest principal type has size $\Omega(2^{2^n})$ as a tree (and $\Omega(2^n)$ even as a shared DAG).

## Depends on

- [Completeness of type inference for closed expressions](infer-complete.md)
- [Existence of principal type schemes](exists-is-principal-scheme.md)

## Proof depends on

- [Completeness of type inference for closed expressions](infer-complete.md)
- [Existence of principal type schemes](exists-is-principal-scheme.md)

## Expansion

Formalize Hindley–Milner (Damas–Milner) `let`-polymorphic type inference (`let x = e_1 in e_2` generalizes free type variables of `e_1` not in the environment) and the standard `DTIME(2^{n^k})` acceptance problem for deterministic Turing machines running in exponential time $2^{n^k}$. Prove: (1) (**Upper bound**) Running Robinson unification on the expanded `let`-free term (which has at most $2^{O(n)}$ syntactic size after iterating nested `let` bindings) runs in deterministic exponential time $2^{O(n)}$; (2) (**Lower bound**) Follow Mairson's construction encoding Church-style Boolean vectors, pairing, and $2^n$-step Turing machine transition functions directly inside nested `let` bindings so that a linear-size ML term is typable if and only if the simulated deterministic exponential-time machine accepts.

## Sources

- H. G. Mairson, "Deciding ML typability is complete for deterministic exponential time", *Proceedings of the 17th ACM SIGPLAN–SIGACT Symposium on Principles of Programming Languages (POPL 1990)*, 382–401.
- A. J. Kfoury, J. Tiuryn, and P. Urzyczyn, "ML typability is DEXPTIME-complete", *Proceedings of CAAP 1990*, LNCS 431, Springer, 1990, 206–220.
