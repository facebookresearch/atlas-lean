# Internal satisfaction agrees with relativization

For every formula $\varphi(x_1, \dots, x_n)$ of the language of set theory,

$$\mathrm{ZF} \vdash \forall X\ \forall x_1, \dots, x_n \in X\ \bigl(X \models \ulcorner\varphi\urcorner(x_1, \dots, x_n) \leftrightarrow \varphi^X(x_1, \dots, x_n)\bigr),$$

where $X \models f$ is the satisfaction relation defined inside set theory from codes of formulas
and $\varphi^X$ is the relativization of $\varphi$ to the set $X$. This is a schema, one theorem of
ZF for each formula of the metatheory; satisfaction is a single formula that also applies to codes
that do not come from formulas of the metatheory.

## Depends on

- [Codes of formulas and internal satisfaction](codes-of-formulas-and-satisfaction.md)
- [Relativization and transitive models of set theory](relativization-and-transitive-models.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.5 (internal truth versus
  external truth) and the remark on non-standard codes after Proposition 2.8,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
