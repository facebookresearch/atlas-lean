# Cartwright–Curien–Felleisen: sequential algorithms are fully abstract for SPCF

Adding an error-sensitive catch operator to PCF makes sequentiality observable, and the model of concrete data structures and sequential algorithms becomes fully abstract and universal.

**Theorem (Cartwright, Curien and Felleisen, 1994).** Let SPCF be PCF extended with error constants and a catch operator that observes which argument a function evaluates first, and let the model be the category of filiform concrete data structures with sequential algorithms as morphisms. Then this model is fully abstract for SPCF: two SPCF terms of the same type are observationally equivalent if and only if their denotations are equal. The model is moreover universal at every type, that is, every finite element of the model is the denotation of some SPCF term, and the error-sensitive observations are exactly what is needed to make the sequentiality structure of a function observable from within the language.

## Expansion

A formalization needs concrete data structures, their states, the definition of sequential algorithms as certain strategies on cells and values, and the cartesian closed structure of the resulting category. The interpretation of SPCF assigns to each constant the corresponding algorithm, with catch interpreted by the algorithm inspecting the first cell queried.

Full abstraction is proved from definability (universality) in the standard way: distinct denotations differ at a finite element, which is definable, and the defining term yields a separating context. Adequacy of the interpretation with respect to the operational semantics is needed first.

Key unstated prerequisites needed before this node is ready for formalization:

- Concrete data structures, their states and the definition of sequential algorithms with composition.
- Computational adequacy of the interpretation for the operational semantics of SPCF.
- Definability of finite elements, from which full abstraction follows by the separation argument.

## Depends on

- [The Scott model of PCF is not fully abstract](../../domain-theoretic-models/the-scott-model-of-pcf-is-not-fully-abstract.md)
- [Parallel or is not definable in PCF](../../domain-theoretic-models/parallel-or-is-not-definable-in-pcf.md)

## Proof depends on

- [The Scott model of PCF is not fully abstract](../../domain-theoretic-models/the-scott-model-of-pcf-is-not-fully-abstract.md)
- [Parallel or is not definable in PCF](../../domain-theoretic-models/parallel-or-is-not-definable-in-pcf.md)
- [Weak initiality of the fully abstract model of PCF](../../domain-theoretic-models/weak-initiality-of-the-fully-abstract-model-of-pcf.md)

## Sources

- R. Cartwright, P.-L. Curien and M. Felleisen, Fully abstract semantics for observably sequential languages, Information and Computation 111(2) (1994), 297–401, [https://doi.org/10.1006/inco.1994.1047](https://doi.org/10.1006/inco.1994.1047) (main theorems).
