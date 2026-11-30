# Foundation is equivalent to ∈-induction over ZF without Foundation

Let $\mathrm{ZF}^-$ be ZF without the axiom of Foundation. The *$\in$-induction schema* consists of
the sentences

$$\forall \vec z\,\bigl[\forall x\,\bigl(\forall y\,(y \in x \to \varphi(y, \vec z)) \to \varphi(x, \vec z)\bigr) \to \forall x\,\varphi(x, \vec z)\bigr],$$

one for each formula $\varphi(x, \vec z)$ of the language of set theory. Then the theories
$\mathrm{ZF}^-$ + Foundation (which is ZF) and $\mathrm{ZF}^-$ + the $\in$-induction schema derive
the same sentences: each axiom of either theory is derivable in the other.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](zf-axioms.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Exercise 1.9 (1),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
