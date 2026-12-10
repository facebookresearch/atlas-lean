# Relativizing derivations to a nonempty class

Let $T$ be a first-order theory in a language containing $\in$, let $C(x, \vec p)$ be a formula
defining, for each value of the parameters $\vec p$, a class $C_{\vec p}$, and let $\theta(\vec p)$ be a
formula such that $T \vdash \forall \vec p\,(\theta(\vec p) \to \exists x\, C(x, \vec p))$. If
$\varphi_1, \dots, \varphi_n$ and $\psi$ are sentences of the language of set theory and $\psi$
follows from $\varphi_1, \dots, \varphi_n$ in first-order logic, then

$$T \vdash \forall \vec p\,\bigl(\theta(\vec p) \to (\varphi_1^{C_{\vec p}} \land \dots \land \varphi_n^{C_{\vec p}} \to \psi^{C_{\vec p}})\bigr).$$

Consequently, let $T'$ be a theory in the language of set theory such that
$T \vdash \forall \vec p\,(\theta(\vec p) \to \varphi^{C_{\vec p}})$ for every axiom $\varphi$ of
$T'$, and $T \vdash \exists \vec p\ \theta(\vec p)$. Then $T'$ is consistent relative to $T$: if $T$ is
consistent, so is $T'$. Indeed a derivation of a contradiction from finitely many axioms of $T'$
relativizes, for parameters satisfying $\theta$, to a contradiction in $T$.

Without parameters, with $\theta$ true, this says that an inner model $C$ of $T'$ in $T$ gives the
relative consistency of $T'$. With parameters it covers forcing: in the theory with a countable
transitive model constant $M$, take $\theta(G)$ to say that $G$ is an $M$-generic filter on a given
forcing notion in $M$ and $C_G = M[G]$; that theory proves $\exists G\ \theta(G)$ but defines no
particular $G$.

## Depends on

- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md)
- [Consistent set of formulas](../../../Logic/first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md)
- [Consistent set of formulas](../../../Logic/first-order-logic/g-del-s-completeness-theorem/consistent.md)

The proof is by induction on the formula or derivation, using these definitions.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Proposition 1.17 (logical reasoning
  relative to a provably nonempty class), Definition 1.18, Proposition 1.19, Corollary 1.20,
  Definition 1.22 and Proposition 1.23 (relative consistency using an inner model),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 2, Lemma 2 (relativization of derivable formulas to a nonempty term, which may contain
  parameters), and Section 7, the proof of Theorem 40 (the transfer for a set variable $M$), <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
