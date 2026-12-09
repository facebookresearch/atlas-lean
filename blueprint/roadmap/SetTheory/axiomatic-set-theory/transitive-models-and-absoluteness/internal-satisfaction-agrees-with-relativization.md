# Internal satisfaction agrees with relativization

For every formula $\varphi(x_1, \dots, x_n)$ of the language of set theory,

$$\mathrm{ZF} \vdash \forall X \neq \emptyset\ \forall x_1, \dots, x_n \in X\ \bigl(X \models \ulcorner\varphi\urcorner(x_1, \dots, x_n) \leftrightarrow \varphi^X(x_1, \dots, x_n)\bigr),$$

where $X \models f$ is the satisfaction relation defined inside set theory from codes of formulas
and $\varphi^X$ is the relativization of $\varphi$ to the set $X$. This is a schema, one theorem of
ZF for each formula of the metatheory; satisfaction is a single formula that also applies to codes
that do not come from formulas of the metatheory. The hypothesis $X \neq \emptyset$ is needed for
sentences: $\forall y\,(y = y)$ holds relativized to $\emptyset$, but
$\emptyset \models \ulcorner\forall y\,(y = y)\urcorner$ fails, since there is no valuation in $\emptyset$.
For $n \ge 1$ the equivalence also holds at $\emptyset$, vacuously.

## Depends on

- [Codes of formulas and internal satisfaction](codes-of-formulas-and-satisfaction.md)
- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)

## Proof depends on

- [Codes of formulas and internal satisfaction](codes-of-formulas-and-satisfaction.md)
- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)

The proof is by induction on the formula or derivation, using these definitions.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.5 (internal truth versus
  external truth) and the remark on non-standard codes after Proposition 2.8,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>. Proposition 2.5 is stated for all
  sets $X$; it omits the hypothesis $X \neq \emptyset$, without which the case of sentences fails.
