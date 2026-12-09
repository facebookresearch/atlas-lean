# Countable transitive models of finite fragments of ZFC

For every finite list $\varphi_0, \dots, \varphi_{n-1}$ of sentences of the language of set theory,

$$\mathrm{ZFC} \vdash \bigl(\varphi_0 \land \dots \land \varphi_{n-1}\bigr) \to \exists N\,\bigl(N \text{ is countable} \land N \text{ is transitive} \land \varphi_0^N \land \dots \land \varphi_{n-1}^N\bigr).$$

In particular, for each finite set $\Phi$ of axioms of ZFC, ZFC proves that there is a countable
transitive set $N$ with $N \models \Phi$. This is a schema, one theorem for each finite list. It
does not give a countable transitive model of all of ZFC. Such a model would be a standard model of
ZFC, one whose members are well-founded sets and whose membership relation is $\in$, and the
existence of a standard model of ZFC is a stronger assumption than the consistency of ZFC.

## Depends on

- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../zermelo-fraenkel-axioms/zfc-axioms.md)

## Proof depends on

- [Lévy reflection theorem](reflection-theorem.md)
- [Countable elementary submodels of (M, ∈)](countable-elementary-submodel.md)
- [Mostowski collapse of an extensional set](mostowski-collapse.md)
- [Internal satisfaction agrees with relativization](internal-satisfaction-agrees-with-relativization.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 7, Lemma 38 and Lemma 39 (proved from Theorems 8, 36 and 37),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- T. Y. Chow, "A beginner's guide to forcing", in T. Y. Chow and D. C. Isaksen (eds.),
  *Communicating Mathematics*, Contemporary Mathematics 479, American Mathematical Society, 2009,
  pp. 25–40, <https://doi.org/10.1090/conm/479/09340>, cited from the accepted version,
  <https://arxiv.org/abs/0712.1320v2>: Section 3.3 and its
  footnote 3 (the existence of a standard model of ZFC is a stronger assumption than the
  consistency of ZFC).
