# Some-branch termination of the standard chase on all instances is Π⁰₂-complete

Let $\Sigma$ be a finite set of tuple-generating dependencies over a finite relational schema with positive arities. Constants are allowed in the dependencies. An instance is a finite set of facts over that schema, possibly empty, whose entries are constants or labelled nulls.

Write $\mathsf{CT}^{\mathsf{std}}_{\forall\exists}$ for the class of such $\Sigma$ for which **every** instance admits **some** terminating standard chase sequence. Each step fires one active trigger and uses distinct fresh nulls for the existential variables. Termination requires a state with no active trigger, possibly the initial state. The sequence need not be chosen uniformly across instances.

**Theorem (Grahne and Onet).** Given $\Sigma$, membership in $\mathsf{CT}^{\mathsf{std}}_{\forall\exists}$ is $\Pi^0_2$-complete under computable many-one reductions and is undecidable.

## Depends on

- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)
- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The emptiness index set is Π⁰₁-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Existential termination of a restricted chase knowledge base is RE-complete](restricted-chase-existential-kb-termination.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Uniform termination of word rewriting is Π⁰₂-complete](uniform-word-rewriting-termination.md)
- [Uniform word rewriting termination reduces to some-branch standard chase termination](word-rewriting-to-standard-chase.md)

## Sources

- Gösta Grahne and Adrian Onet, [*Anatomy of the Chase*](https://users.encs.concordia.ca/~grahne/papers/fundamenta-chase.pdf), Fundamenta Informaticae 157(3), 2018, §2 (pp. 225–230), §4.2 (pp. 236–237) and Theorem 5.15 (p. 249).
- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, [*Restricted Chase Termination: You Want More than Fairness*](https://arxiv.org/pdf/2505.16551v1), Proceedings of the ACM on Management of Data 3(2), 2025, article 109, §2 (p. 109:3), Table 1 (Restricted, Rule Set, Sometimes) and §3 (pp. 109:5–109:6), for the formulation with null-free starting databases.
