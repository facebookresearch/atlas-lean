# Berg-Winter-von Hippel theorem: facilitated diffusion combining 3D excursions and 1D sliding speeds up DNA target location

A protein searching DNA for a target site by alternating three-dimensional diffusion with one-dimensional sliding along nonspecific DNA can bind faster than the three-dimensional diffusion limit, because sliding enlarges the effective target.

Let a protein diffuse in three dimensions with coefficient $D_3>0$, bind nonspecifically to DNA, slide along it with one-dimensional coefficient $D_1>0$ and dissociate at rate $k_{\mathrm{off}}>0$, so that a nonspecific binding event explores a sliding length $\ell_s=\sqrt{D_1/k_{\mathrm{off}}}$. Assume, as in the source, that the target is reached either directly or by sliding, that $\ell_s$ is small compared with the DNA's persistence length and large compared with the target size $b$, and that DNA is at the concentration regime treated there.

**Theorem (Berg, Winter and von Hippel, 1981).** Under the hypotheses above, the association rate to the target equals a diffusion-limited rate to an effective target of linear size of order $\ell_s$, and as a function of the fraction of time spent sliding it is maximal when the times spent in one-dimensional and three-dimensional search are comparable; the maximal rate exceeds the Smoluchowski rate to the bare target by a factor of order $\ell_s/b$:

$$
\frac{k_{\mathrm{assoc}}^{\max}}{4\pi D_3 b}\ \asymp\ \frac{\ell_s}{b},\qquad \ell_s=\sqrt{D_1/k_{\mathrm{off}}}.
$$

The source also treats hopping and intersegment transfer; with too strong nonspecific binding the protein wastes time sliding over already-scanned DNA, which is why an intermediate binding strength is optimal.

## Depends on

None.

## Proof depends on

- [Smoluchowski's steady radial current](../../../../Biology/biophysics/diffusion-limited-rate/current-eq-smoluchowski.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Model of nonspecific binding, one-dimensional sliding and three-dimensional excursions.
2. Effective target size from one-dimensional diffusion with unbinding.
3. Association rate formula and comparison with the Smoluchowski rate.
4. Optimal partition between one-dimensional and three-dimensional search.

## Sources

- [O. G. Berg, R. B. Winter and P. H. von Hippel, *Diffusion-driven mechanisms of protein translocation on nucleic acids. 1. Models and theory*, Biochemistry 20(24) (1981), 6929-6948.](https://doi.org/10.1021/bi00527a028)
