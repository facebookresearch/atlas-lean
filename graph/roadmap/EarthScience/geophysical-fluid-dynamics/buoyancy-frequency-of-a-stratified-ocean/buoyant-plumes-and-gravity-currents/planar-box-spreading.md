# Planar spreading of a fixed-volume gravity current

A dense current released along a horizontal channel advances in one direction into still fluid. In the inertial box model, let $A>0$ be the conserved volume per unit channel width, $g'>0$ the constant reduced gravity and $L(t)>0$ the distance from the back wall to the front at time $t$ after release. The thickness $h(t)>0$ is uniform in space.

Consider any nonempty interval of times $t>0$ in the self-similar regime. Assume that the speed $U(t)>0$ relative to the ambient satisfies the constant Froude number law and scales with $L(t)/t$. More precisely, take fixed $\mathrm{Fr},k>0$ and require

$$
L(t)h(t)=A,\qquad U(t)=\mathrm{Fr}\sqrt{g'h(t)},\qquad U(t)=k\frac{L(t)}{t}.
$$

Then the planar front-speed scaling is

$$
U(t)=C\,(g'A)^{1/3}t^{-1/3}
$$

throughout that interval, with a positive dimensionless factor $C$ depending only on $\mathrm{Fr}$ and $k$.

## Depends on

- [Froude closure for a gravity-current front](gravity-current-front.md)

## Proof depends on

None.

## Sources

- [F. A. Blanchette, *Sedimentation in a Stratified Ambient*, MIT doctoral thesis (2003), §3.1, pp. 52–54, equation (3.6) and the planar scaling argument preceding (3.11)][blanchette2003sedimentation]. The proportionalities are written with explicit scale factors, without selecting an empirical prefactor.
- [E. H. Fyhn, K. Y. Lervåg, Å. Ervik and Ø. Wilhelmsen, *A consistent reduction of the two-layer shallow-water equations to an accurate one-layer spreading model*, Physics of Fluids 31 (2019), 122103, arXiv:1902.04648v3, §I, equations (1) and (3) (reduced gravity and mean-depth convention)][fyhn2019spreading].

[blanchette2003sedimentation]: https://faculty.ucmerced.edu/fblanchette/research/main.pdf
[fyhn2019spreading]: https://arxiv.org/abs/1902.04648v3
