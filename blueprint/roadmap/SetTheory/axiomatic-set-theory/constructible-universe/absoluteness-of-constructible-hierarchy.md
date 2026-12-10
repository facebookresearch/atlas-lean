# Absoluteness of the constructible hierarchy

Let $M$ be a class of ZF (given by a formula) that is a transitive model of ZF: ZF proves that $M$ is
nonempty and transitive, and $\mathrm{ZF} \vdash \varphi^M$ for every axiom $\varphi$ of ZF. Then the
operation $\alpha \mapsto L_\alpha$ is absolute for $M$:

$$\mathrm{ZF} \vdash \forall \alpha \in \mathrm{On} \cap M\ \forall y\ \bigl(y = L_\alpha \leftrightarrow (y \in M \land (y = L_\alpha)^M)\bigr).$$

In words, for every ordinal $\alpha$ of $M$, the set $L_\alpha$ computed in $M$ is the true
$L_\alpha$, and it belongs to $M$.

## Depends on

- [The constructible hierarchy and the constructible universe L](constructible-hierarchy.md)
- [Relativization of a formula to a class or set](../transitive-models-and-absoluteness/relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](../transitive-models-and-absoluteness/transitive-model-of-a-theory.md)
- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

- [The constructible hierarchy is Σ₁-definable](constructible-hierarchy-is-sigma-one.md)
- [Σ₁ formulas are upward absolute for transitive classes](../transitive-models-and-absoluteness/sigma-one-upward-absoluteness.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Fact 2.29 and Proposition 2.30 (stated
  there for any standard set theory $T$ and transitive model $M$ of ZF in $T$; here for $T$ = ZF),
  with Chapter 1, Propositions 1.29 and 1.34 (upward absoluteness of $\Sigma_1$ formulas, proved
  from the relativization of bounded formulas, Proposition 1.27),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
