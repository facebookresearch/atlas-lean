# Updating functions and path-dependent SDEs

An updating function $\Phi$ turns an initial state $e$ in a Polish space $E$ and a continuous path $x$ started at $0$ into a
continuous path in $E$, nonanticipatively and with a pathwise Markov property: the future of $\Phi(e, x)$ after time $t$ depends
only on its value at $t$ and on the increments of $x$ after $t$. Examples record the path itself, its running integral, or its
running maximum. The card also defines the path-dependent stochastic differential equation driven by an updating function.

## Idea

Given an Itô process $Y$ and a path functional $Z = \Phi(Z_0, Y)$, Brunick and Shreve study when a weak solution of the
path-dependent equation on this card, with coefficients that are functions of the current state of $\Phi$, has the same
one-dimensional marginal laws as $Z$ (see Sources). Path functionals such as the running maximum and the running integral arise in
models of path-dependent options; the setting relates to Gyöngy's mimicking theorem.

## Statements

- [Updating function](updating-function.md)
- [Path-dependent SDE of an updating function](path-dependent-sde-of-an-updating-function.md)

## Sources

- G. Brunick and S. Shreve, "Mimicking an Itô process by a solution of a stochastic differential equation", *The Annals of Applied Probability* 23(4):1584–1628, 2013, <https://doi.org/10.1214/12-aap881>, Section 3.
