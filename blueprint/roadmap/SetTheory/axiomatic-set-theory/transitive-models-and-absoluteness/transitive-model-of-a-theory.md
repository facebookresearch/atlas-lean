# Transitive model of a theory

This page defines when a class or a set, taken with the membership relation, is a transitive model of a theory in the language of set theory, such as ZF.

Let $W$ be a class of the object theory, given by a formula $W(x)$ (possibly with parameters), or a
set. $W$ is *transitive* when every member of a member of $W$ is a member of $W$. Let $T$ be a theory,
a set of formulas of the language of set theory, built from atomic formulas with $\lnot$, $\lor$ and
$\exists$, each of which shares no variable with $W$. For $\varphi \in T$, the *relativization*
$\varphi^W$ is defined by recursion on $\varphi$: atomic formulas are unchanged,
$(\lnot\varphi)^W = \lnot(\varphi^W)$, $(\varphi \lor \psi)^W = \varphi^W \lor \psi^W$, and
$(\exists v\,\varphi)^W = \exists v\,(v \in W \land \varphi^W)$, where $\psi$ is a formula and $v$ a
variable. Thus $\varphi^W$ bounds every quantifier of $\varphi$ by $W$ and says that $\varphi$ holds in
$(W, \in)$. $W \models T$ means $\varphi^W$ for each $\varphi \in T$; when $T$ is infinite, as for ZF,
this is a schema of statements, one for each member of $T$, not a single sentence.

**Definition.** A *transitive model* of
a theory $T$ is a nonempty transitive $W$ with $W \models T$.

## Depends on

- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md)
- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)

## Proof depends on

None.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Definition 1.32,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
