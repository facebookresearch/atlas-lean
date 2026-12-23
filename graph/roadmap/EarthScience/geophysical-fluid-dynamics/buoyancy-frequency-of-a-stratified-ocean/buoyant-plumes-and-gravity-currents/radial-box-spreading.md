# Radial spreading of a fixed-volume gravity current

Consider an axisymmetric dense current spreading over a horizontal bed into still fluid. In the inertial box model, let $V>0$ be its conserved volume and $g'>0$ its constant reduced gravity. At time $t$ after release the current occupies a disk of radius $R(t)>0$ with uniform thickness $h(t)>0$.

Consider any nonempty interval of times $t>0$ in the self-similar regime. Suppose the radial speed $U(t)>0$ relative to the ambient obeys the constant Froude number law and is proportional to $R(t)/t$. That is, for fixed $\mathrm{Fr},k>0$,

$$
\pi R(t)^2h(t)=V,\qquad U(t)=\mathrm{Fr}\sqrt{g'h(t)},\qquad U(t)=k\frac{R(t)}{t}.
$$

Then the radial front-speed scaling is

$$
U(t)=C\,(g'V)^{1/4}t^{-1/2}
$$

throughout that interval, with a positive dimensionless factor $C$ depending only on $\mathrm{Fr}$ and $k$.

## Depends on

- [Froude closure for a gravity-current front](gravity-current-front.md)

## Proof depends on

None.

## Sources

- [F. A. Blanchette, *Sedimentation in a Stratified Ambient*, MIT doctoral thesis (2003), §3.1, pp. 53–54, equation (3.6) and the radial scaling argument at (3.12)][blanchette2003sedimentation]. The proportionalities are written with explicit scale factors, without selecting an empirical prefactor.
- [E. H. Fyhn, K. Y. Lervåg, Å. Ervik and Ø. Wilhelmsen, *A consistent reduction of the two-layer shallow-water equations to an accurate one-layer spreading model*, Physics of Fluids 31 (2019), 122103, arXiv:1902.04648v3, §I, equations (1) and (3) (reduced gravity and mean-depth convention)][fyhn2019spreading].

[blanchette2003sedimentation]: https://faculty.ucmerced.edu/fblanchette/research/main.pdf
[fyhn2019spreading]: https://arxiv.org/abs/1902.04648v3
