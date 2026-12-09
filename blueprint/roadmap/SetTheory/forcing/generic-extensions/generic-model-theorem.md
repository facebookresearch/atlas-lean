# The generic model theorem

Let $M$ be a countable transitive model of ZFC, $(P, \le, 1_P) \in M$ a forcing notion, and $G$ an
$M$-generic filter on $P$. Then:

1. $M[G]$ is transitive, $M \subseteq M[G]$ and $G \in M[G]$;
2. $M[G]$ and $M$ have the same ordinals: $M[G] \cap \mathrm{On} = M \cap \mathrm{On}$;
3. $M[G]$ is a model of ZFC: $\varphi^{M[G]}$ holds for every axiom $\varphi$ of ZFC;
4. $M[G]$ is the $\subseteq$-least transitive model of ZF without the power set axiom that contains
   $M \cup \{G\}$ as a subset.

Here "$M$ is a countable transitive model of ZFC" is read as in the theory obtained by adjoining to
ZFC a constant $M$ with the axioms "$M$ is countable and transitive" and $\varphi^M$ for each axiom
$\varphi$ of ZFC, which is consistent if ZFC is
([consistency with a countable transitive model constant](../../axiomatic-set-theory/transitive-models-and-absoluteness/consistency-with-countable-transitive-model-constant.md)).
Item 3 is a schema, one statement for each axiom of ZFC.

## Depends on

- [Names and the generic extension M[G]](generic-extension.md)
- [Forcing notions and generic filters](generic-filter.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Relativization of a formula to a class or set](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/transitive-model-of-a-theory.md)

## Proof depends on

- [The forcing theorem](forcing-theorem.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 8, Lemmas 45, 48, 49 and 51 and Theorem 52, and Section 11, Theorems 62–66 (Separation,
  Power set, Replacement and Choice in $M[G]$, and minimality of $M[G]$ among transitive models of
  ZF without Power set, which the source calls $\mathrm{ZF}^-$, containing $M \cup \{G\}$),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
