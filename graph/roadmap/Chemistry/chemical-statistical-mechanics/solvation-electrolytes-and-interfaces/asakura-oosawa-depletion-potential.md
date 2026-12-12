# Asakura-Oosawa Depletion Potential

Integrating out an ideal bath of non-adsorbing depletants gives two hard colloidal spheres an exact effective attraction equal to minus the osmotic pressure times the overlap volume of their excluded shells.

Let colloids be hard spheres of radius $R>0$ and let depletants be ideal (mutually non-interacting) particles whose centers cannot come within distance $a=R+\delta$ of a colloid center, $\delta>0$. Hold the depletants grand-canonically at activity $z_p>0$ and temperature $T>0$ in a periodic box $\Lambda$, so their reservoir osmotic pressure is $\Pi=kTz_p$. For colloid centers $X_1,\dots,X_N$ in $\Lambda$ with no hard-core overlap, integrating out the depletants gives the exact effective energy

$$
U_{\mathrm{eff}}(X_1,\dots,X_N)=-\Pi\lvert\Lambda\rvert+\Pi\left\lvert\bigcup_{i=1}^{N}B(X_i,a)\right\rvert.
$$

For two colloids at center distance $r$, up to an $r$-independent constant, this is the pair potential

$$
w(r)=\begin{cases}+\infty, & r<2R,\\ -\Pi\,\frac{\pi}{12}(4a+r)(2a-r)^2, & 2R\leq r\leq 2a,\\ 0, & r>2a,\end{cases}
$$

where $\frac{\pi}{12}(4a+r)(2a-r)^2=\frac{4\pi}{3}a^3\left(1-\frac{3r}{4a}+\frac{r^3}{16a^3}\right)$ is the overlap volume of two balls of radius $a$. For $N$ colloids, $U_{\mathrm{eff}}$ equals a constant plus $\sum_{i<j}w(\lvert X_i-X_j\rvert)$ whenever no three exclusion balls have a common point, which holds for all hard-core-allowed configurations if $\delta/R<2/\sqrt{3}-1$.

## Context

The Asakura-Oosawa (Vrij) model is the canonical exactly solvable example of an entropic, purely osmotic attraction and explains depletion flocculation and phase separation in colloid-polymer mixtures.

## Depends on

None.

## Proof depends on

None.

## Expansion

For ideal depletants the grand partition function at fixed colloid positions is $\exp(z_p\lvert\Lambda\setminus\bigcup_iB(X_i,a)\rvert)$, since each depletant independently explores the free volume; taking $-kT\ln$ gives the effective energy. Inclusion-exclusion for the union volume gives the single-ball, pair-overlap and higher terms; the pair overlap is the lens volume computed by integrating circular cross-sections. Three balls of radius $a$ whose centers are pairwise at distance at least $2R$ have a common point only if $a\geq 2R/\sqrt{3}$, by the circumradius of the triangle of centers, giving the pairwise-additivity criterion. Prerequisites are the Poisson (ideal-gas) grand partition function, measure-theoretic inclusion-exclusion, and the elementary geometry of lens volumes and triangle circumradii.

## Sources

- S. Asakura and F. Oosawa, On interaction between two bodies immersed in a solution of macromolecules, J. Chem. Phys. 22 (1954) 1255-1256. [doi:10.1063/1.1740347](https://doi.org/10.1063/1.1740347)
- A. Vrij, Polymers at interfaces and the interactions in colloidal dispersions, Pure Appl. Chem. 48 (1976) 471-483. [doi:10.1351/pac197648040471](https://doi.org/10.1351/pac197648040471)
