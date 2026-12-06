# ZFC: Zermelo–Fraenkel set theory with the axiom of choice

The *axiom of choice* AC is the following sentence of the language of set theory: every set $x$ of
nonempty, pairwise disjoint sets has a set $y$ that meets each member of $x$ in exactly one element,

$$\forall x\,\Bigl(\bigl(\forall u\,(u \in x \to \exists v\, v \in u) \land \forall u\,\forall u'\,(u \in x \land u' \in x \land u \ne u' \to \lnot \exists v\,(v \in u \land v \in u'))\bigr) \to \exists y\,\forall u\,\bigl(u \in x \to \exists v\,(v \in u \land v \in y \land \forall v'\,(v' \in u \land v' \in y \to v' = v))\bigr)\Bigr).$$

*ZFC* is the first-order theory ZF together with AC. The independence results for AC concern this
sentence of the object language: whether ZF derives AC or $\lnot$AC is unrelated to which choice
principles a metatheory, or a proof assistant, uses when it reasons about models of ZF.

## Expansion

Statement prerequisites:

- [Zermelo–Fraenkel set theory ZF as a first-order theory](zf-axioms.md)

Proof prerequisites:

None for the definition.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 1 (the axiom of choice in this form; ZFC is ZF together with AC),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
