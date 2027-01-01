# The degree-one Hodge–Tate extension of a smooth proper curve

Let $p$ be a prime and $K$ a complete discretely valued field of characteristic
zero with perfect residue field of characteristic $p$. Fix an algebraic closure
$\overline K$, put $G_K=\operatorname{Gal}(\overline K/K)$ and let $C$ be the
completion of $\overline K$. For $r\in\mathbb Z$, write $C(r)$ for $C$ with
action $g\cdot c=\chi(g)^r g(c)$, where $\chi$ is the $p$-adic cyclotomic
character.

For a smooth proper geometrically connected curve $X$ over $K$, put

$$
\begin{aligned}
A_X &= C\otimes_K H^1(X,\mathcal O_X),\\
E_X &= C\otimes_{\mathbb Q_p} H^1_{\mathrm{\acute{e}t}}(X_{\overline K},\mathbb Q_p),\\
B_X &= C(-1)\otimes_K H^0(X,\Omega^1_{X/K}).
\end{aligned}
$$

The $G_K$-action is diagonal on $E_X$ and acts only on the first tensor
factor of $A_X$ and $B_X$. The Hodge–Tate edge maps give a short exact
sequence of finite-dimensional $C$-vector spaces with continuous semilinear
$G_K$-action and $C$-linear equivariant arrows:

$$
0\longrightarrow A_X\xrightarrow{\iota_X} E_X\xrightarrow{q_X} B_X\longrightarrow 0.
$$

For every $K$-morphism $f:X'\to X$ between such curves, pullback gives a
map of these exact sequences from $X$ to $X'$. On $A_X$ it is coherent
pullback, on $E_X$ geometric étale pullback, and on $B_X$ it is the usual
pullback of regular differentials, with the scalar factors unchanged.
The field $K$ need not be finite over $\mathbb Q_p$, and $X$ need not have
good reduction.

## Depends on

- [Cyclotomic character and Tate twists](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [First étale cohomology with finite coefficients](../../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md) and [rational adic cohomology](../../../grothendieck-topologies/l-adic-cohomology/geometric-adic-galois-operators/adic-cohomology.md), with $\ell=p$
- [Coherent cohomology](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md)
- [Sheaves of relative algebraic differential forms](../../../schemes-and-morphisms/sheaves-of-modules-on-schemes/differential-forms-on-schemes/forms.md) and [pullback of one-forms](../../../schemes-and-morphisms/sheaves-of-modules-on-schemes/differential-forms-on-schemes/local-differential-pullbacks/pullback-differential.md)

## Proof depends on

The comparison input for every $K$ above is a convergent first-quadrant
$G_K$-equivariant Hodge–Tate spectral sequence

$$
E_2^{i,j}=C(-j)\otimes_K H^i(X,\Omega^j_{X/K})
\quad\Longrightarrow\quad
C\otimes_{\mathbb Q_p}H^{i+j}_{\mathrm{\acute{e}t}}(X_{\overline K},\mathbb Q_p).
$$

The comparison, filtration and edge maps must respect the continuous
semilinear $G_K$-actions and be natural for $K$-morphisms.
In particular, the map on the row $j=1$ must be induced by pullback of
differentials and the map on the abutment by geometric étale pullback.

- For $Y=(X_C)^{\mathrm{an}}$ and the projection $\nu$ from its pro-étale
  site to its étale site, the inputs to Leray are equivariant primitive
  comparison with the cohomology of the completed structure sheaf
  $\widehat{\mathcal O}_Y$ and the natural identifications
  $R^j\nu_*\widehat{\mathcal O}_Y\cong\Omega^j_{Y/C}(-j)$.
  These require compatibility with [cohomology pullback](../../../grothendieck-topologies/l-adic-cohomology/pro-etale-cohomology-functoriality/continuous-cohomology-pullback.md)
  and the [maps on completed structure sheaves](../../../p-adic-cohomology/p-adic-de-rham-comparison-and-period-sheaves/analytic-period-pullback-sources/natural-period-maps.md).
- The identifications with algebraic cohomology require geometric étale
  comparison, proper [non-Archimedean GAGA](../../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-gaga-and-topological-properties.md)
  for coherent cohomology and coherent base change from $K$ to $C$.
- [Finiteness of coherent cohomology](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/finite-coherent-cohomology.md)
  and the dimension bound $H^i(X,\mathcal O_X)=0$ for $i>1$ on a curve.

## Expansion

Distinguish naturality of the higher direct image calculation from naturality
of the Leray edge maps. The [comparison over $\mathbb Q_p$](../../../p-adic-cohomology/hodge-tate-comparison/hodge-tate-comparison.md)
uses the same twist convention. An equivariant isomorphism for each object
over that field alone does not provide the functorial comparison over $K$.

## Sources

The degree-one sequence is derived here from the comparison inputs above.
The reference gives context for the Hodge–Tate decomposition.

- Olivier Brinon and Brian Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version,
  2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: Theorem 2.2.3, p. 13, for smooth proper schemes over a
  $p$-adic field and all degrees (not read; unverified).
