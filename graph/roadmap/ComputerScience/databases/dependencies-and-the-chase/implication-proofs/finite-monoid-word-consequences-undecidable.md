# Word consequences over finite monoids are undecidable

Letters are natural numbers. An input consists of a finite list $E$ of equations $s = t$ and one further equation $u = v$, where $s, t, u, v$ are finite words over $\mathbb N$, the empty word allowed; inputs are coded by natural numbers in the standard primitive recursive way. Let $\Gamma$ be the finite set of letters that occur in the input, and $\Gamma^*$ the monoid of finite words over $\Gamma$ under concatenation, whose identity is the empty word. Say that $E$ implies $u = v$ over finite monoids if, for every finite monoid $M$ and every monoid homomorphism $h : \Gamma^* \to M$ (so $h(xy) = h(x)h(y)$ for all words $x, y$, and $h$ sends the empty word to the identity of $M$) with $h(s) = h(t)$ for every equation $s = t$ in $E$, one has $h(u) = h(v)$.

No multi-stack machine [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $E$ implies $u = v$ over finite monoids. The problem quantifies over all finite monoids; its input is not the multiplication table of one given finite monoid.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md), for quasi-identities between nonempty words and their satisfaction in a semigroup
- [The uniform word problem for finite semigroups is undecidable](../../../../GroupTheory/semigroups-and-monoids/algorithmic-problems-for-finite-semigroups/uniform-word-problem-for-finite-semigroups.md), applied to the inputs whose words are all nonempty
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, §9.2, “The Word Problem for (Finite) Monoids”, p. 199, which defines implication of an equation by a finite set of equations over finite monoids and states that the word problem for finite monoids is undecidable. The bibliographic notes of Chapter 9 (p. 211) attribute this result to Y. Gurevich (1966).
