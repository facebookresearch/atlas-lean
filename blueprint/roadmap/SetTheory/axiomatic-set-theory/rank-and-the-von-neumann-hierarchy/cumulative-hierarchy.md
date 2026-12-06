# The cumulative hierarchy in ZF

Work in ZF without Foundation. The *cumulative hierarchy* $(V_\alpha)_{\alpha \in \mathrm{On}}$ is
defined by transfinite recursion on the ordinals by

$$V_\alpha = \bigcup_{\beta < \alpha} \mathcal{P}(V_\beta).$$

Formally, the formula expressing that $f$ is a function with domain $\alpha$ and
$f(\beta) = \bigcup_{\gamma < \beta} \mathcal{P}(f(\gamma))$ for every $\beta < \alpha$ is functional
in $\alpha \in \mathrm{On}$, and from it one obtains a formula $\psi(\alpha, X)$ of the language of
set theory such that ZF without Foundation proves
$\forall \alpha \in \mathrm{On}\ \exists! X\ \psi(\alpha, X)$ and the recursion above; one writes
$X = V_\alpha$ for $\psi(\alpha, X)$. The class $V = \bigcup_{\alpha \in \mathrm{On}} V_\alpha$ is
the class defined by the formula $\exists \alpha \in \mathrm{On}\ \exists X\,(X = V_\alpha \land x \in X)$.

This is a construction inside the object theory, by a formula of the language of set theory; it
is not a statement about any particular model of set theory.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

Existence and uniqueness of the stages use transfinite recursion on ordinals in ZF without Foundation (Miquel, Exercise 1.11(2)–(3)).

## Expansion

State the object-theory recursion principle for a set ordinal $\alpha$ in ZF without Foundation. Apply it to the displayed power-set recursion to obtain the unique function on $\alpha$. An ambient recursion on type-theoretic ordinals is not this prerequisite.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Exercise 1.11 (1)–(3) (the recursion
  $V_\alpha = \bigcup_{\beta<\alpha} \mathcal{P}(V_\beta)$ in ZF without Regularity, and the formula
  $X = V_\alpha$), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
