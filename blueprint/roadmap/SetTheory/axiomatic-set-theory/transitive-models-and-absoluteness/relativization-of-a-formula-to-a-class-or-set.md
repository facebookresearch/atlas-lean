# Relativization of a formula to a class or set

This page defines how a formula of the language of set theory is read inside a class or a set $W$, so that its quantifiers range only over members of $W$. It also introduces the notation $W \models \varphi$ and its use for sets of formulas such as ZF.

Let $W$ be a class of the object theory, given by a formula $W(x)$ (possibly with parameters), or a
set. Let $\varphi$ and $\psi$ be formulas of the language of set theory, built from atomic formulas with
$\lnot$, $\lor$ and $\exists$, that share no variable with $W$, and let $v$ be a variable.

**Definition.** The *relativization* $\varphi^W$ is
defined by recursion on $\varphi$: atomic formulas are unchanged,
$(\lnot\varphi)^W = \lnot(\varphi^W)$, $(\varphi \lor \psi)^W = \varphi^W \lor \psi^W$, and
$(\exists v\,\varphi)^W = \exists v\,(v \in W \land \varphi^W)$. Thus $\varphi^W$ bounds every
quantifier of $\varphi$ by $W$ and says that $\varphi$ holds in $(W, \in)$; one writes
$W \models \varphi$. For a set $\Phi$ of formulas, $W \models \Phi$ means $\varphi^W$ for each
$\varphi \in \Phi$; when $\Phi$ is infinite, as for ZF, this is a schema of statements, one for each
member of $\Phi$, not a single sentence.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

None.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 2, Definition 1 and the discussion after it,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
