# Definable power set

Work in ZF, with the set $\mathrm{Form}$ of codes of formulas of the language of set theory and,
for each set $X$, the satisfaction relation $X \models f(x_1, \dots, x_n)$ of the structure
$(X, \in)$, both defined inside set theory. A set $Y$ is a *definable subset* of $X$ if
$Y \subseteq X$ and there are a code $f \in \mathrm{Form}$ with free variables among
$x_0, \dots, x_n$ and parameters $a_1, \dots, a_n \in X$ such that for all $x \in X$,

$$x \in Y \iff X \models f(x, a_1, \dots, a_n).$$

The *definable power set* of $X$ is $\mathrm{Def}(X) = \{Y \in \mathcal{P}(X) : Y \text{ is a definable subset of } X\}$,
a set by Separation, since "$Y$ is a definable subset of $X$" is expressed by a formula of the
language of set theory. For each formula $\varphi(x, x_1, \dots, x_n)$ of the metatheory and all
$x_1, \dots, x_n \in X$, ZF proves $\{x \in X : \varphi^X(x, x_1, \dots, x_n)\} \in \mathrm{Def}(X)$.

## Depends on

- [Relativization and transitive models of set theory](../transitive-models-and-absoluteness/relativization-and-transitive-models.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Sections 2.1–2.2: Definitions 2.1–2.3
  (codes of formulas, truth values, satisfaction), Proposition 2.5, Definition 2.7 and
  Proposition 2.8, <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
