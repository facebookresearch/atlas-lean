# Enriched categories and full functor mapping objects

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $A,B$ be $V$-categories. If the objects
of $A$ form a small set, the
[small-end construction](small-enriched-ends.md) supplies every [mapping object](mapping-object.md)
of the [enriched functor category](enriched-functor-category.md). Its
[underlying category](underlying-functor-category.md) has $V$-natural transformations
as arrows. Ordinary naturality between the underlying functors can be weaker.

Naturality can also be considered for a selection of mapping objects. Let $C,D$
be $V$-categories, $P:C\otimes A\to B$ and $Q:D\otimes A\to B$ be $V$-functors, and
suppose the end

$$
H(c,d)=[A,B]\,(P(c,-),Q(d,-))
$$

exists for each $c,d$, without requiring $A$ small. The $V$-functor structure on
$H:C^{\mathrm{op}}\otimes D\to V$ is uniquely specified by requiring the projections
$H(c,d)\to B(P(c,x),Q(d,x))$ to be $V$-natural in $c,d$ as well as in $x$.

## Depends on

- [Small enriched ends as equalizers](small-enriched-ends.md)
- [Mapping object between enriched functors](mapping-object.md)
- [Enriched naturality and ordinary naturality](naturality-comparison.md)
- [Underlying category of the enriched functor category](underlying-functor-category.md)
- [Joint enriched evaluation](joint-evaluation.md)
- [Precomposition and postcomposition on enriched mapping objects](mapping-variance.md)

## Proof depends on

## Expansion

1. Separate the functoriality of ends with parameters from its application to $H$.
   Include both tests for naturality after projection in (2.19), keeping the case
   $D=C$ with a repeated variable distinct from the two independent variables.
2. Develop the evaluation correspondence (2.20)–(2.25) on functors and transformations.
   When $[A,B]$ exists, identify $H$ with (2.24) and relate the hom-object action
   (2.26) to the transformation action (2.27).
3. For the free/evaluation comparison, distinguish the [free functor at an object](../free-enriched-functors-and-enriched-adjunctions/free-evaluation/object.md)
   and its [ordinary adjunction with evaluation](../free-enriched-functors-and-enriched-adjunctions/free-evaluation/adjunction.md)
   from the free $V$-category on an ordinary category in §2.5. Require a source for
   the comparison on whole hom-objects, including its naturality in the coefficient
   and target; an identification of ordinary categories such as (2.40) is not that statement.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  London Mathematical Society Lecture Note Series 64, Cambridge University Press, 1982;
  Reprints in Theory and Applications of Categories 10 (2005), corrected through
  December 2023, §§1.2–1.3, (1.7)–(1.13); §2.1, (2.1)–(2.7); §2.2, (2.10)–(2.12)
  and (2.14)–(2.19); §2.3, (2.20)–(2.27); §2.5, (2.39)–(2.40) for the free $V$-category.
