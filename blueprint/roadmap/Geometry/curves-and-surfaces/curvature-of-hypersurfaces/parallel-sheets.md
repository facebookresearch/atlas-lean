# Parallel sheets and the radii at which they lose rank

Moving each point of a hypersurface the same signed distance along its unit normal need not preserve an immersion. Which tangent directions collapse can be read at the starting point; collisions of different normal lines are a separate question.

## Expansion

- On a smooth hypersurface with chosen unit normal $N$ define $F_t(p)=p+tN(p)$. Under the ambient identification of tangent vectors, $dF_t=I-tS$, where $S=-dN$. Thus $F_t$ is an immersion at $p$ just when no eigenvalue $k$ of $S_p$ has $tk=1$.
- For the full normal map $(p,t)\mapsto p+tN(p)$ the parameter derivative is $N(p)$, orthogonal to the image of $I-tS_p$. A focal point based at $p$ with signed normal parameter $t$ is a critical value at this particular preimage: it occurs at $t=1/k$ for $k\ne0$, with nullity equal to the multiplicity of $k$. A zero principal curvature gives no finite focal radius.
- On a regular local sheet use the transported normal $N_t(F_t(p))=N(p)$, not a sign chosen anew from a parametrisation. Its shape operator on the common tangent hyperplane is $S_p(I-tS_p)^{-1}$, so the curvature belonging to a principal line becomes $k/(1-tk)$.
- On an oriented surface in three-space the area factor is $|(1-tk_1)(1-tk_2)|$. For a compact embedded smooth surface without boundary and with a global unit normal, all sufficiently small $|t|$ give embedded parallel surfaces and both factors are positive. Consequently $A(t)=A(0)-t\int H_\Sigma\,dA+t^2\int K\,dA$, integrating on the original surface with $H_\Sigma=k_1+k_2$.
- On a connected surface with $S=I$, the unit displacement $p+N(p)$ has zero differential and is a single centre; the image lies on its unit sphere. This conclusion is containment, not surjectivity onto the sphere.
- More generally, a connected subset of a smooth oriented surface on which $S=I$ lies in a single unit sphere, and one on which $S=0$ lies in an affine plane. No paths inside the subset are needed: in the sphere case the coordinate functions of $p+N(p)$ have zero differential there; in the plane case first the components of $N$, then height in the resulting constant normal direction, have this property. Their connected sets of critical values are singletons for nonempty subsets.

## Depends on

- [Principal curvatures and signed trace](quadratic-contact.md)
- [Riemannian volume](../../riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Sard's theorem for maps into Euclidean space](../../differential-topology/sard-s-theorem/sard-theorem.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=322), §8.3, Proposition 8.9 and proof, pp. 322–324 (normal-map differential, focal parameters and multiplicities).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=96), §10D, Exercises 10.8–9 and 10.11, pp. 96–97; hints and the connected-subset variant, pp. 195–196. The regular-sheet curvature formula follows by differentiating the transported normal in the offset parametrisation.
