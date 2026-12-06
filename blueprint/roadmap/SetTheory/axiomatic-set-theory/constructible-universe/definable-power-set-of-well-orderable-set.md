# The definable power set of a well-orderable set is well-orderable

Work in ZF, without the axiom of choice. If a set $X$ can be well-ordered, then $\mathrm{Def}(X)$
can be well-ordered. Moreover there is a functional relation, defined in ZF, that assigns to every
set $X$ with a well-ordering $\le_X$ a well-ordering $\le_{\mathrm{Def}(X)}$ of $\mathrm{Def}(X)$:
order the triples $(n, f, (x_1, \dots, x_n))$ with $f$ a code of a formula in $n + 1$ free
variables and $x_i \in X$ by $n$, then by a fixed well-ordering of the countable set of codes, then
lexicographically by $\le_X$; and order each $Y \in \mathrm{Def}(X)$ by the least triple that
defines it over $X$.

## Depends on

- [Definable power set](definable-power-set.md)

## Proof depends on

The construction in Miquel, Proposition 2.13, requires a fixed well-order of the countable set of formula codes and the lexicographic well-orders on finite powers of the parameter set.

## Expansion

The construction in Miquel, Proposition 2.13, requires a fixed well-order of the countable set of formula codes and the lexicographic well-orders on finite powers of the parameter set. State the missing prerequisites in the same foundational theory before using this node as a proof task.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.13 and its proof,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
