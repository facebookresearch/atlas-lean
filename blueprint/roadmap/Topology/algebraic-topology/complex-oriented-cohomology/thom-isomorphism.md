# Thom isomorphism for complex bundles

For a rank $r$ complex vector bundle $V\to X$ over a finite CW complex, the Thom space is
$\operatorname{Th}(V)=D(V)/S(V)$, with the sphere bundle collapsed to the basepoint. A complex orientation of $E$ gives a Thom class
$u_V\in E^{2r}(D(V),S(V))$. On each disk fiber it restricts to the suspended unit in the cohomology of $(D^{2r},S^{2r-1})$.

The cup product with $u_V$ gives an isomorphism

$$
E^k(X)\xrightarrow{\;\;a\mapsto p^*a\smile u_V\;\;} E^{k+2r}(D(V),S(V))
   \cong \widetilde E^{k+2r}(\operatorname{Th}(V)),
$$

where $p:D(V)\to X$ is the projection. The class is natural under pullback and multiplicative for direct sums. Its pullback along the zero section is the Euler class. The fiber normalization fixes which generator is used in the isomorphism.

## Depends on

- [Complex orientation](complex-orientation.md)

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-latex2.pdf), Part II, §4, the Thom class construction and Thom isomorphism.
