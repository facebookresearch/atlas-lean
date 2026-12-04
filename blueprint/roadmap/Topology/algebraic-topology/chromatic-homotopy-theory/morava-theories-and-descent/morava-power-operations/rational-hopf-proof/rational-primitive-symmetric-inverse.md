# The explicit symmetric inverse of rational free powers

For the Hopf algebra H above and its primitive R-module P, the algebra map phi:Sym_R(P)→H induced by primitive inclusion is an isomorphism. Its inverse is

$$
\Psi(h)=\sum_{r=0}^{m}\frac1{r!}\operatorname{sym}\big(e^{\otimes r}\Delta^{(r)}h\big)
$$

on weight m, with the r=0 term the counit. Sym uses the full graded signs.

## Proof sketch

The projector e is an infinitesimal character. Its inclusion into Sym(P) therefore has a convolution exponential that is an algebra map; expand the coproduct on a product to verify this by the finite binomial formula, retaining the graded signs. That exponential is Psi. Applying phi gives exp_star(log_star(id))=id in each weight. On every primitive p, Psi(p)=p, so Psi phi is identity by the universal property of Sym(P). Thus both inverse identities hold over R. For odd primitive generators the graded symmetry and2 being a unit give the exterior relation. The actual identification P=Gamma^q tensor omega^(q/2) still uses the cited full primitive comparison; it is not removed by this reconstruction step.

## Depends on

- [The actual rational free-power Hopf data](../rational-hopf-models/free-power-rational-hopf-data.md)
- [The primitive submodule of the typed Hopf object](../rational-hopf-models/primitive-submodule-of-the-typed-hopf-object.md)
- [The symmetric algebra in the fixed twisted coefficient category](../rational-hopf-models/twisted-graded-symmetric-algebra.md)
- [The universal property of the twisted symmetric algebra](../rational-hopf-models/twisted-symmetric-algebra-universal-property.md)

## Proof depends on

- [The finite convolution projector onto rational primitives](finite-convolution-primitive-projector.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 7.3,p. 358 (arXiv v2 Proposition 7.4), the primitive-generated rational free-power comparison with the explicit finite exponential inverse.
