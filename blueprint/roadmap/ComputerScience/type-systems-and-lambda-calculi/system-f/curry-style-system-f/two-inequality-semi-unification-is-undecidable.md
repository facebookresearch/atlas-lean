# Two-inequality semi-unification is undecidable

This page asks whether an algorithm can decide two-inequality semi-unification. That problem asks whether a pair of inequalities between simple types has a solution, and it is used to study typability in Curry-style System F.

*Simple types* are built from type variables $a, b, \ldots$ by the arrow: every type variable is a simple type, and if $\sigma$ and $\tau$ are simple types, then so is $\sigma \to \tau$. A *substitution* is a map from type variables to simple types. It is extended to all simple types by $\varphi(\sigma \to \tau) = \varphi(\sigma) \to \varphi(\tau)$.

An instance of [two-inequality semi-unification](two-inequality-semi-unification.md) is a quadruple of simple types $\sigma_1, \tau_1, \sigma_2, \tau_2$, written as the two inequalities $\sigma_1 \le \tau_1$ and $\sigma_2 \le \tau_2$. A *solution* of the instance is a substitution $\varphi$ for which there exist substitutions $\psi_1$ and $\psi_2$ with $\psi_1(\varphi(\sigma_1)) = \varphi(\tau_1)$ and $\psi_2(\varphi(\sigma_2)) = \varphi(\tau_2)$. The problem asks, given an instance, whether it has a solution. The problem is *undecidable* when no algorithm, given any instance, terminates and answers correctly whether that instance has a solution.

**Theorem.** [Two-inequality semi-unification](two-inequality-semi-unification.md) is undecidable (Kfoury, Tiuryn and Urzyczyn).

## Depends on

- [Two-inequality semi-unification](two-inequality-semi-unification.md)

## Proof depends on

None.

## Sources

- A. Dudenhefner, "The undecidability of System F typability and type checking for reductionists", *Proceedings of the 36th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS)*, 2021, <https://ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf>: Theorem 31.
