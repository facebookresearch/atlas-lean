# Hilbert's first problem: the continuum hypothesis

If ZFC is consistent, then ZFC + CH and ZFC + ¬CH are both consistent, where CH is the continuum hypothesis $2^{\aleph_0} = \aleph_1$ written as a sentence of the first-order language of set theory. So the axioms of ZFC neither prove nor refute CH, unless they are contradictory. The first half is Gödel's theorem (1938) and the second is Cohen's (1963).

Hilbert asked for a proof of Cantor's statement that every infinite set of real numbers is equinumerous either with the natural numbers or with all the real numbers, and for a proof that the real numbers can be well-ordered, if possible by naming an order (Problem 1, pp. 445–447). In ZFC, Cantor's statement is equivalent to CH. Reading the problem as the question whether ZFC decides CH is the standard modern reading.

## Idea

Cantor proved that the real numbers cannot be counted, that is, $\aleph_0 < 2^{\aleph_0}$. The continuum hypothesis says that no cardinal lies strictly between the two, so that $2^{\aleph_0}$ is the next cardinal, $\aleph_1$. Gödel defined the class $L$ of constructible sets and showed in ZF that $L$ satisfies the axioms of ZFC and CH. A contradiction in ZFC + CH would therefore give one in ZF, so ZFC cannot refute CH unless it is contradictory: this is [Gödel's relative consistency theorem](../../axiomatic-set-theory/constructible-universe/goedel-relative-consistency.md). Cohen invented forcing, which adjoins new sets to a countable transitive model while keeping control of what the extension satisfies. Adjoining $\aleph_2$ new real numbers without changing the cardinals gives a model in which CH fails, and the argument can be arranged so that it assumes only the consistency of ZFC, not the existence of such a model: this is [Cohen's relative consistency theorem](../../forcing/generic-extensions/cohen-relative-consistency-of-not-ch.md), by which ZFC cannot prove CH unless it is contradictory. Both results are relative: each derives the consistency of a stronger theory from that of ZFC, and neither says whether ZFC is consistent.

The second half of the problem has a different answer. Zermelo proved in 1904 that the axiom of choice gives [every set a well-ordering](../well-ordering-theorem.md), the real numbers included, and over ZF [the two are equivalent](../../sets-functions-relations/axiom-of-choice/choice-equivalences.md). His proof does not name an order, and naming one is what Hilbert had hoped for.

## Statements

- [Independence of the continuum hypothesis from ZFC](independence-of-the-continuum-hypothesis.md)
- [Continuum hypothesis](continuum-hypothesis.md): the statement $2^{\aleph_0} = \aleph_1$ itself
- [Equivalent forms of the continuum hypothesis](equivalent-forms-of-the-continuum-hypoth.md): the same statement with $\mathfrak{c}$ written for $2^{\aleph_0}$

## In Mathlib

- [The cardinality of the continuum, $\mathfrak{c} = 2^{\aleph_0}$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Continuum.lean#L31 "Cardinal.continuum")
- [$\aleph_1 \le \mathfrak{c}$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Continuum.lean#L85 "Cardinal.aleph_one_le_continuum")
- [The real numbers have cardinality $\mathfrak{c}$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Cardinality.lean#L185 "Cardinal.mk_real")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 1, pp. 445–447. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- K. Gödel, *The consistency of the axiom of choice and of the generalized continuum-hypothesis*, Proc. Nat. Acad. Sci. U.S.A. 24 (1938), 556–557.
- K. Gödel, *The Consistency of the Axiom of Choice and of the Generalized Continuum-Hypothesis with the Axioms of Set Theory*, Annals of Mathematics Studies 3, Princeton University Press, 1940.
- P. J. Cohen, *The independence of the continuum hypothesis*, Proc. Nat. Acad. Sci. U.S.A. 50 (1963), 1143–1148, and *II*, 51 (1964), 105–110.
- E. Zermelo, *Beweis, daß jede Menge wohlgeordnet werden kann*, Math. Ann. 59 (1904), 514–516.
- D. A. Martin, *Hilbert's first problem: the continuum hypothesis*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 81–92.
