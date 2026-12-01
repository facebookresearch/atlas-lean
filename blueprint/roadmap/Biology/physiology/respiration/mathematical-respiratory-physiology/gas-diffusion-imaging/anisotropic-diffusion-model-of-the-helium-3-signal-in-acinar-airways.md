# Anisotropic diffusion model of the helium-3 signal in acinar airways

Each acinar airway is treated as a cylinder in which helium-3 diffuses with a longitudinal apparent diffusion coefficient
$D_L$ along the axis and a transverse coefficient $D_T$ across it, with $D_L > D_T > 0$. For an airway whose axis makes
angle $\alpha$ with the diffusion-sensitizing gradient, the apparent diffusion coefficient is

$$\mathrm{ADC}(\alpha) = D_L \cos^2\alpha + D_T \sin^2\alpha ,$$

and its signal at diffusion weighting $b \ge 0$ is $S_0 \exp[-b\, \mathrm{ADC}(\alpha)]$, with $S_0 > 0$. The airways in a
voxel are taken to be identical, with orientations uniformly distributed on the sphere (density $\sin\alpha / 2$ on
$[0, \pi]$), so the voxel signal is

$$S(b) = S_0 \int_0^\pi \frac{\sin\alpha}{2} \exp\bigl[-b\,(D_L \cos^2\alpha + D_T \sin^2\alpha)\bigr]\, d\alpha .$$

The mean diffusivity and the anisotropy are $\bar D = \tfrac13 D_L + \tfrac23 D_T$ and $D_{AN} = D_L - D_T$. The values of
$D_L$ and $D_T$ are effective values for the voxel and are estimated by fitting $S(b)$ to multi-$b$ measurements.

## Depends on

## Proof depends on

## Sources

- D. A. Yablonskiy, A. L. Sukstanskii, J. C. Leawoods, D. S. Gierada, G. L. Bretthorst, S. S. Lefrak, J. D. Cooper and M. S. Conradi, "Quantitative
                    in vivo
                    assessment of lung microstructure at the alveolar level with hyperpolarized
                    ³
                    He diffusion MRI", *Proceedings of the National Academy of Sciences* 99(5) (2002), 3111–3116, <https://doi.org/10.1073/pnas.052594699>; open-access full text of the published article, read as the PMC article page (equations as images) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC122481/>, Theory: single-airway apparent diffusion coefficient (Equation 4), uniform orientation density $g(\alpha) = \sin\alpha/2$ and the voxel signal (Equation 5, first line), $\bar D$ and $D_{AN}$ (Equation 6), the assumption that all airways in a voxel are similar with effective $D_L$ and $D_T$. The equations were read from the page images.
