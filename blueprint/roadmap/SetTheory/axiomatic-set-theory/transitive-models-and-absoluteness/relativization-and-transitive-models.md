# Relativization and transitive models of set theory

Let $W$ be a class of the object theory, given by a formula $W(x)$ (possibly with parameters), or a
set, and let $\varphi$ be a formula of the language of set theory, built from atomic formulas with
$\lnot$, $\lor$ and $\exists$, that shares no variable with $W$. The *relativization* $\varphi^W$ is
defined by recursion on $\varphi$: atomic formulas are unchanged,
$(\lnot\varphi)^W = \lnot(\varphi^W)$, $(\varphi \lor \psi)^W = \varphi^W \lor \psi^W$, and
$(\exists v\,\varphi)^W = \exists v\,(v \in W \land \varphi^W)$. Thus $\varphi^W$ bounds every
quantifier of $\varphi$ by $W$ and says that $\varphi$ holds in $(W, \in)$; one writes
$W \models \varphi$. For a set $\Phi$ of formulas, $W \models \Phi$ means $\varphi^W$ for each
$\varphi \in \Phi$; when $\Phi$ is infinite, as for ZF, this is a schema of statements, one for each
member of $\Phi$, not a single sentence.

$W$ is *transitive* when every member of a member of $W$ is a member of $W$. A *transitive model* of
a theory $T$ is a nonempty transitive $W$ with $W \models T$. When $W$ is a set, $\varphi^W$ agrees
with the satisfaction relation of the structure $(W, \in)$ defined inside set theory from codes of
formulas: for each formula $\varphi(x_1, \dots, x_n)$, ZF proves that for every set $X$ and all
$x_1, \dots, x_n \in X$, $X \models \ulcorner\varphi\urcorner(x_1, \dots, x_n)$ if and only if
$\varphi^X(x_1, \dots, x_n)$.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 2, Definition 1 (relativization) and the discussion after it,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Definition 1.32 (transitive model),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>, and Chapter 2, Proposition 2.5
  (internal truth versus relativization), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
