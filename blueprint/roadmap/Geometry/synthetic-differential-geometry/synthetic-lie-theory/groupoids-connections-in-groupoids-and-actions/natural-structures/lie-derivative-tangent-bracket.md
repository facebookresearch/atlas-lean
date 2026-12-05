# Lie derivative on the tangent bundle is the bracket

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying Kock's KL schemes for $D_k(V)$ and $\widetilde D(m,n)$, with the
specified openness notion and formally étale open inclusions. Manifolds use
finite-free charts. All statements are uniform in generalized elements and parameters.

For $E=TM$ with its tautological tangent order-one natural action,
$L\circ(X^{(1)},Y^{(1)})=[X,Y]$ for vector fields $X,Y$.
Thus $L_XY=[X,Y]$.

At $m$, inverse covariant jet transport gives

$$d_1L_XY=(j_m^1X_{d_1})^{-1}\mathbin{a}Y(X_{d_1}m)-Y(m).$$

Evaluate at $d_2$ and use tangent subtraction by affine combinations:
the value is $q-q'+m$, with
$q=X_{-d_1}Y_{d_2}X_{d_1}(m)$ and $q'=Y_{d_2}(m)$.
The manifold pentagon identity makes this $[X,Y](m,d_1d_2)$.
Cancelling the universally quantified KL coefficient $d_1$ proves
equality at every $d_2$. The proof uses the manifold
ML1/ML2 instances, affine subtraction and the pentagon, without a
full-MR strong-difference hypothesis.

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
  Cambridge University Press, 2010, §5.4 (‘Lie derivative’); §4.2 (‘Addition of tangent vectors’); §4.9 (‘Lie bracket of vector fields’);
  the treatment of lie derivative on the tangent bundle is the bracket.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Differential forms with values in groups*,
  Bulletin of the Australian Mathematical Society 25 (1982), 357–386, §8, the coordinate pentagon in the proof of Lemma 8.2.
  [Published article](https://users-math.au.dk/kock/DFVG.pdf).
  Related formal-manifold or $\operatorname{Diff}(F)$ case; uses the full Weil scheme.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Proposition 5.4.2, (5.4.2), using (4.2.4) and Proposition 4.9.1(1). These are locators in that beta, not in the printed edition.
