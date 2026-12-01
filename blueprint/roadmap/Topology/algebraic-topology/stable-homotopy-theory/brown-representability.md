# Brown representability for reduced cohomology theories

Let $\widetilde h^*$ be a reduced generalized cohomology theory on based
CW complexes satisfying the wedge axiom for arbitrary wedges. There is a
spectrum $E$ and isomorphisms

$$
\widetilde h^q(X)\cong[\Sigma^\infty X,\Sigma^q E]
$$

for all based CW complexes $X$ and all integers $q$, natural in $X$
and compatible with suspension.

## Proof sketch

Brown's representability theorem for based spaces gives representing
spaces $E_q$ for the individual degrees. The suspension isomorphisms and
the suspension-loop adjunction identify the functors represented by $E_q$
and $\Omega E_{q+1}$. Applying the natural identifications and their
inverses to the two identity maps produces mutually inverse maps
$E_q\rightleftarrows\Omega E_{q+1}$ in the homotopy category. Their adjoints give the structure
maps of an $\Omega$-spectrum representing the graded theory.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [The category of spectra](spectra.md)
- [Suspension spectra](suspension-spectra.md)

## Expansion

First isolate degreewise Brown representability on the based homotopy
category of CW complexes, checking the wedge and Mayer–Vietoris
conditions. Compare the functors represented by adjacent degrees via
the given suspension isomorphisms, then use the representing identity
maps to assemble the
representing spaces into an $\Omega$-spectrum. Finally identify its
represented groups through the suspension-spectrum adjunction,
including for disconnected based CW complexes.

## Sources

- E. H. Brown, Jr., “Cohomology theories,” *Annals of Mathematics* **75** (1962), 467–484.
- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-latex2.pdf), University of Chicago Press, 1974, Part III, §2, pp. 173–175, for the representing $\Omega$-spectrum, and §6, Remark 6.5.
