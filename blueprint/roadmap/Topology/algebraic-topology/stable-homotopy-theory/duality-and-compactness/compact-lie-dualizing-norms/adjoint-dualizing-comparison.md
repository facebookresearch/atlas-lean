# Compact Lie dualizing spectra are adjoint representation spheres

For every compact Lie group $G$ there is an equivalence of naive $G$-spectra
$D_G\simeq S^{\operatorname{Ad}_G}$, where the right side is the suspension
spectrum of the one-point compactification of the real adjoint representation.
This is the retained $1\times G$-action; it need not be trivial. In particular
no identification of $BG$ as a compact closed manifold is required.

## Proof sketch

Apply $G\times1$ homotopy fixed points to the two-sided logarithm duality
equivalence. For the first action the function spectrum in that equivalence
is coinduced, with the first action by left translation on the argument.
More explicitly, an equivariant function $u$ from $EG_+$ to the function object
is determined by $k(v)=u(v)(1)$: its inverse formula is $u(v)(y)=k(y^{-1}v)$.
The second action then takes $k(v)$ to $\operatorname{Ad}_h k(h^{-1}v)$.
The constant-function map from the adjoint sphere is equivariant for this
action and is an underlying equivalence by contractibility of $EG$. This
identifies the derived fixed points with the adjoint sphere, with its
adjoint action, not merely with an unequivariant sphere. The subgroup in
this calculation is the one in the definition of $D_G$ and in the formula
on Klein's p. 449.

## Depends on

- [The Spivak–Klein spectral local system](dualizing-local-system.md)
- [The equivariant logarithm duality pairing of a compact Lie group](regular-group-log-pairing.md)

## Expansion

Compare the derived coinduced fixed-point object with the adjoint sphere
through evaluation and the constant-function comparison. Track the second
action through the fixed-point model and the stable localization.

## Sources

- J. R. Klein, *The dualizing spectrum of a topological group*, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), definition on p. 422, Theorem 10.1 and the proof sketch, pp. 448–449.
- T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Definition I.4.2, p. 235, and the retained-action group formula, p. 236; Corollary I.4.3 and its proof, p. 238.
