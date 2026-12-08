# The homotopy cofiber of a generating cell attachment

In the simplicial symmetric model, attach one cell to a generating-cell
spectrum $E$ by a pushout of $F_n∂Δ[r]_+\to F_nΔ[r]_+$. The
inclusion $E\to E'$ is a stable cofibration. Its derived cofiber is
$F_n(Δ[r]_+/∂Δ[r]_+)$, hence $\Sigma^{r-n}\mathbb S$ in the
stable localization. In particular, finitely many such generating cells
yield a finite sphere-cell spectrum in the derived sense.

## Proof sketch

The ordinary attachment is a pushout along a free boundary cofibration
between stably cofibrant spectra, and the old cell spectrum $E$ is
stably cofibrant. Mapping into a stably fibrant spectrum sends the
boundary cofibration to a Kan fibration, so the pullback of mapping
complexes is a homotopy pullback. Thus the attachment square is a
pushout in the localization. The same argument applied to the
cofibration $E\to E'$ makes $E'/E$ its derived cofiber. Since $F_n$
preserves ordinary colimits, this quotient is $F_nQ_r$, where
$Q_r=\Delta[r]_+/\partial\Delta[r]_+$, including $Q_0=S^0$.

Put $L=\Delta[1]/\partial\Delta[1]$, $T=F_0L$, and $P=F_1S^0$.
In pointed simplicial sets the span obtained by pointing
$\Delta[1]\leftarrow\partial\Delta[1]\to *$ at vertex zero computes
its derived pushout: into a pointed Kan complex, the boundary inclusion
induces a Kan fibration of mapping complexes. Since the pointed interval
is contractible and its pointed boundary is $S^0$, this pushout represents
the intrinsic suspension of $S^0$. The derived $F_0$ is a left adjoint on
the localizations and preserves zero and this pushout. Thus
$T\simeq\Sigma\mathbb S$ for the intrinsic suspension in the stable
HSS localization. For stably cofibrant $X$, smashing on the left by $X$
is also left Quillen. Its derived functor takes the suspension pushout
of $\mathbb S$ to that of $X$, giving $X\wedge^{\mathbf L}T\simeq\Sigma X$.
The free-smash isomorphism identifies $P\wedge T$ with $F_1 L$.
HSS Example 3.1.10 gives the stable equivalence
$\lambda:F_1L\to F_0S^0$ adjoint to the identity of $L$.
Thus smashing with $P$ gives the inverse shift. This computation uses
only the suspension pushout and not a comparison of point-set cotensors.

For the sphere coordinates when $r>0$, use cube coordinates
$x_1,\dots,x_r$ in factor order and simplex barycentric coordinates
$t_0,\dots,t_r$ in vertex order. The interior map from the cube to the
simplex is given by $u_i=x_i/(1-x_i)$,
$t_0=(1+\sum_{i=1}^r u_i)^{-1}$ and $t_i=u_i t_0$ for $1\le i\le r$.
This is orientation-preserving for the coordinates $(t_1,\dots,t_r)$.
It extends to the one-point compactifications, giving a based
homeomorphism $|L^{\wedge r}|\to |Q_r|$. The two realization–singular
units give a pointed weak-equivalence zigzag between the simplicial
models, not an equality of those models. In degree zero use the identity
of $S^0$. Applying $F_n$ takes the comparison to stable equivalences.
The free-smash formula and cofibrancy give
$F_n(L^{\wedge r})\simeq P^{\wedge n}\wedge^{\mathbf L}T^{\wedge r}$.
Cancel a last $P$ against a first $T$ at each step using $\lambda$, keeping
the order of the remaining factors. Interpreting the remaining factors
as intrinsic shifts gives a chosen equivalence
$e:\Sigma^{r-n}\mathbb S\xrightarrow{\simeq}F_nQ_r$, using the inverse of
the cancellation equivalence. In particular, this treats degree zero
and the case $n>r$ without any additional hypothesis.

Let $\delta:F_nQ_r\to\Sigma E$ be the boundary of the cofiber sequence.
In the signed inverse rotation, the map into $E$ is represented in the
homotopy category by $-\eta_E^{-1}\circ\Omega\delta$, where
$\eta_E:E\xrightarrow{\simeq}\Omega\Sigma E$ is the intrinsic unit.
Under the chosen identification $\Omega e$, the attaching map from
$\Sigma^{r-n-1}\mathbb S$ is therefore represented by
$-\eta_E^{-1}\circ\Omega\delta\circ\Omega e$. The cofiber and its boundary
come from the pushout, independently of these sphere coordinates.
The equivalence type is independent of the sphere comparison, but the
coordinate expression of the attaching map uses the specified comparison
and the sign convention; reversing the sphere orientation can change
that expression by degree $-1$.

## Depends on

- [Generating cells in the simplicial symmetric stable model](simplicial-symmetric-generating-cells.md)
- [Finite spectra](../../finite-spectra.md)

## Proof depends on

- [Left adjoints of infinity-categories preserve colimits](../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-left-adjoints-preserve-colimits.md)
- [Free simplicial spheres are sphere shifts](free-simplicial-spheres-are-derived-sphere-shifts.md)
- [The chosen symmetric-spectrum localization is stable](chosen-symmetric-spectrum-localization-is-stable.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)
- [The homotopy category of a stable infinity-category is triangulated](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/stable-category-homotopy-category-triangulated.md)

## Expansion

Compare the attaching pushout, its cofiber and its signed rotation.

## Sources

- M. Hovey, B. Shipley and J. Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *J. Amer. Math. Soc.* 13 (2000), 149–208, Definition 2.2.5, Propositions 2.2.6–2.2.7, Example 3.1.10, Proposition 3.4.2, Theorem 3.4.4, Corollary 3.4.13, and Theorem 5.3.7 and Corollary 5.3.8.
- M. Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), Mathematical Surveys and Monographs 63, AMS (1999), Theorem 3.6.7 and Proposition 4.2.17 for pointed realization, Definition 6.1.1 for the cylinder quotient, and Definition 7.1.5(d), Propositions 7.1.6 and 7.1.8 for signed inverse rotation.
- D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.9.8 and the dual of Remark 7.9.10 for the homotopy pushout comparison, and Proposition 7.10.13 for the derived mapping-space comparison.
- A. Mazel-Gee, [*Quillen adjunctions induce adjunctions of quasicategories*](https://nyjm.albany.edu/j/2016/22-4v.pdf), *New York J. Math.* 22 (2016), 57–93, Theorem 2.1, p. 62, for the adjunction on the localizations.
