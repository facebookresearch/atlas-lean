# Lie derivative on the tangent bundle is the bracket

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying Kock's KL schemes for $D_k(V)$ and $\widetilde D(m,n)$, with the
specified openness notion and formally étale open inclusions. Manifolds use
finite-free charts. All statements are uniform in generalized elements and parameters.

For $E=TM$ with its tautological tangent order-one natural action,
$L\circ(X^{(1)},Y^{(1)})=[X,Y]$ for vector fields $X,Y$.
Thus $L_XY=[X,Y]$, with the existing first-jet endpoint unchanged.

At $m$, inverse covariant jet transport gives
$$d_1L_XY=(j_m^1X_{d_1})^{-1}\mathbin{a}Y(X_{d_1}m)-Y(m).$$
Evaluate at $d_2$ and use tangent subtraction by affine combinations:
the value is $q-q'+m$, with
$q=X_{-d_1}Y_{d_2}X_{d_1}(m)$ and $q'=Y_{d_2}(m)$.
The manifold pentagon identity makes this $[X,Y](m,d_1d_2)$.
Cancelling the universally quantified KL coefficient $d_1$ proves
equality at every $d_2$. This proof uses Kock's manifold instances,
not the stronger MR generalized-KL/strong-difference provider.

## Depends on

- [The Lie derivative](../lie-derivative.md)
- [First-jet and tangent linear groupoids agree](../jet-groupoids/first-jet-tangent-comparison.md)
- [Lie bracket of vector fields](../../../microlinearity-and-tangent-bundles/lie-bracket-of-vector-fields/lie-bracket-of-vector-fields.md)
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Vector field](../../../microlinearity-and-tangent-bundles/vector-fields-and-infinitesimal-transformations/vector-field.md)

## Proof depends on

- [Tangent subtraction by affine combinations](../../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-subtraction-by-affine-combinations.md)
- [The affine pentagon characterization of the Lie bracket](../../../microlinearity-and-tangent-bundles/lie-bracket-of-vector-fields/affine-pentagon-characterization.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, Proposition 5.4.2, (5.4.2), using (4.2.4) and Proposition 4.9.1(1).
  [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
  Locators are checked in the August 7, 2009 beta; print numbering remains to verify.
