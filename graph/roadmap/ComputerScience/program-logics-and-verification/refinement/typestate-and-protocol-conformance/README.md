# Typestate and protocol-conformance verification

A typestate protocol restricts the operations a client can perform on an object. For a system of components, the design question is how to split a protocol into local contracts and synthesize controllers whose combined behaviour meets it.

## Object protocols

- [Typestate automata and protocol conformance](typestate-automata-and-protocol-conformance.md)
- [Soundness of alias-aware typestate abstract interpretation](soundness-of-typestate-abstract-interpretation.md)

## Contracts over a common behaviour space

- [Assume–guarantee contracts over behaviours](behaviour-contract.md)
- [Environments of a behaviour contract](contract-environments.md)
- [Implementations of a behaviour contract](contract-implementations.md)
- [Consistency of a contract](contract-consistency.md)
- [Compatibility of a contract](contract-compatibility.md)
- [Saturation of a behaviour contract](contract-saturation.md)
- [Refinement of saturated contracts](contract-refinement.md)
- [Conjunction of saturated contracts](contract-conjunction.md)

## Composition and the missing component

Given two component specifications, what can their implementations achieve together? Conversely, given the system specification and one component, what must the other component provide?

- [Parallel composition of saturated contracts](contract-composition.md)
- [Implementation and environment conditions for contract completion](contract-completion-conditions.md)
- [The least system contract for two components](contract-composition-least.md)
- [Contract completion by refinement](contract-completion-refinement.md)
- [Three inclusion tests for contract completion](contract-completion-inclusions.md)
- [Quotient of saturated contracts](contract-quotient.md)
- [Adjunction between contract composition and quotient](contract-quotient-adjunction.md)

## Reactive controllers

- [Assume–guarantee specifications for reactive designs](reactive-design-specification.md)
- [From a reactive design specification to game data](reactive-design-game-translation.md)
- [Stored sets in the GR(1) iteration](stored-gr1-iterates.md)
- [Counter and transition relation for GR(1) extraction](gr1-counter-transition-relation.md)
- [Contract decomposition for protocol synthesis](protocol-synthesis-from-local-contracts.md)

See also [the GR(1) winning region as a nested fixpoint](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/the-gr-1-winning-region-as-a-nested-fixpoint.md), [GR(1) synthesis](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/gr-1-synthesis.md), [compositional substitutivity of I/O automaton traces](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/compositional-substitutivity-of-io-automata-traces.md) and [refinement mappings](../refinement-mappings-prove-implementation.md).
