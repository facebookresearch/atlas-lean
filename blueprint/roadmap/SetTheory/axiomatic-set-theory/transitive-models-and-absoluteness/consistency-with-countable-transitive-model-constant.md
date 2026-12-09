# Consistency of a theory with a countable transitive model constant

Let $T$ be a theory in the language of set theory that contains ZFC, and let $c$ be a new constant
symbol. Let $T^{*}$ be the theory in the language with $\in$ and $c$ consisting of $T$, the sentence
"$c$ is countable and transitive", and the sentences $\varphi^c$ for every $\varphi \in T$. If $T$
is consistent, then $T^{*}$ is consistent.

$T^{*}$ asserts, axiom by axiom, that $c$ satisfies each member of $T$; it does not contain the
single sentence "there is a countable transitive model of $T$", which would assert in the object
theory that every axiom of $T$ holds in one set. The existence of a standard (in particular a
transitive) model of ZFC is a stronger assumption than the consistency of ZFC. Relative consistency
proofs by forcing over a countable transitive ground model use $T^{*}$ in this way: an
inconsistency derived from finitely many of its axioms would contradict the consistency of $T$.

## Depends on

- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../zermelo-fraenkel-axioms/zfc-axioms.md)
- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)
- [Consistent set of formulas](../../../Logic/first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Countable transitive models of finite fragments of ZFC](countable-transitive-models-of-finite-fragments.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 7, Theorems 40 and 41 (stated with a new variable $M$ in the role of $c$, with
  $\mathrm{ZFC}^M$ and $T^M$ the relativized axioms), and Section 8 (the ground model situation),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- T. Y. Chow, "A beginner's guide to forcing", in T. Y. Chow and D. C. Isaksen (eds.),
  *Communicating Mathematics*, Contemporary Mathematics 479, American Mathematical Society, 2009,
  pp. 25–40, <https://doi.org/10.1090/conm/479/09340>, cited from the accepted version,
  <https://arxiv.org/abs/0712.1320v2>: Section 3.3 and its
  footnote 3 (the existence of a standard model of ZFC is a stronger assumption than the
  consistency of ZFC).
