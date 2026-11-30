# Relativizing derivations to a nonempty class

Let $T$ be a first-order theory in a language containing $\in$ and $C$ a class of $T$ (a formula
$C(x)$ without parameters) such that $T \vdash \exists x\, C(x)$. If $\varphi_1, \dots, \varphi_n$
and $\psi$ are sentences whose symbols are compatible with $C$ and $\psi$ follows from
$\varphi_1, \dots, \varphi_n$ in first-order logic, then

$$T \vdash \varphi_1^C \land \dots \land \varphi_n^C \to \psi^C.$$

Consequently, if $T'$ is a theory such that $T \vdash \varphi^C$ for every axiom $\varphi$ of $T'$
($C$ is an inner model of $T'$ in $T$), then $T'$ is consistent relative to $T$: if $T$ is
consistent, so is $T'$. Indeed a derivation of a contradiction from finitely many axioms of $T'$
relativizes to a derivation of a contradiction in $T$.

The same argument applies to a constant naming a set, or a set defined in $T$ such as a generic
extension $M[G]$ in a theory with a countable transitive model constant $M$, in place of $C$.

## Depends on

- [Relativization and transitive models of set theory](relativization-and-transitive-models.md)
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md)
- [Consistent set of formulas](../../../Logic/first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Proposition 1.17 (logical reasoning
  relative to a provably nonempty class), Definition 1.18, Proposition 1.19, Corollary 1.20,
  Definition 1.22 and Proposition 1.23 (relative consistency using an inner model),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 2, Lemma 2, and Section 7, the proof of Theorem 40 (the same transfer for a set variable
  $M$), <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
