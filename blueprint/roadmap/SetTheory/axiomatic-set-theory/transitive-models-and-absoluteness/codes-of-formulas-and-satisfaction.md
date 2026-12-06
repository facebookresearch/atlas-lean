# Codes of formulas and internal satisfaction

Work in ZF. Variables are coded by natural numbers, and formulas of the language of set theory,
built from $x = y$, $x \in y$, $\lnot$, $\lor$ and $\exists$, are coded by hereditarily finite sets:
$x \mathbin{\dot=} y = (0, (x, y))$, $x \mathbin{\dot\in} y = (1, (x, y))$,
$\dot\lnot f = (2, f)$, $f_1 \mathbin{\dot\lor} f_2 = (3, (f_1, f_2))$ and
$\dot\exists x\, f = (4, (x, f))$. The set $\mathrm{Form}$ of *internal formulas* is the least
subset of $V_\omega$ closed under these constructions. Each formula $\varphi$ of the metatheory has
a code $\ulcorner\varphi\urcorner$ with $\mathrm{ZF} \vdash \ulcorner\varphi\urcorner \in \mathrm{Form}$.

For a set $X$, a *valuation* in $X$ is a function from the variables to $X$, and the *truth value*
$\mathrm{Val}_X(f)$ of $f \in \mathrm{Form}$ is the set of valuations defined by recursion on $f$:
$\mathrm{Val}_X(x \mathbin{\dot=} y) = \{\rho : \rho(x) = \rho(y)\}$,
$\mathrm{Val}_X(x \mathbin{\dot\in} y) = \{\rho : \rho(x) \in \rho(y)\}$, complement for
$\dot\lnot$, union for $\dot\lor$, and
$\mathrm{Val}_X(\dot\exists x\, f) = \{\rho : \exists a \in X\ (\rho[x \mapsto a] \in \mathrm{Val}_X(f))\}$.
For $f$ with free variables among $x_1, \dots, x_n$ and $a_1, \dots, a_n \in X$, the *satisfaction*
relation $X \models f(a_1, \dots, a_n)$ holds when some valuation sending each $x_i$ to $a_i$ lies in
$\mathrm{Val}_X(f)$; for nonempty $X$ this holds if and only if every such valuation lies in
$\mathrm{Val}_X(f)$. Satisfaction is defined by one formula of the language of set theory, uniformly
in all sets $X$ and all $f$. For $X = \emptyset$ there is no valuation, so $\emptyset \models f$ fails for
every $f$, and "some" and "every" differ.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](../rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

None for the definition.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Section 2.1: Definition 2.1 (the set
  $\mathrm{Form}$), Section 2.1.2 (codes of external formulas), Definitions 2.2 and 2.3, Fact 2.4
  and the definition of the satisfaction predicate,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>. The notes state that "some" and
  "every" agree without the hypothesis that $X$ is nonempty; at $X = \emptyset$ they differ.
