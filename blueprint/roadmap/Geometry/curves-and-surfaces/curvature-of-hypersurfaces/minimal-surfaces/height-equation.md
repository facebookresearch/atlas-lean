# The height equation and Scherk’s graph

When a surface is the graph of a smooth height $h$, changing $h$ without changing its boundary trace gives vertical test variations. The resulting flux depends only on the slope. Scherk’s example separates the two slope variables and exhibits an embedded minimal graph whose height has no finite continuous extension to the boundary of its square.

## Expansion

- On the closure of a bounded smooth planar domain $D$, prescribe $h|_{\partial D}$ and put $W=(1+|\nabla h|^2)^{1/2}$. For a smooth height the area is $\int_D W\,dx\,dy$; in a direction $\eta\in C_c^\infty(D)$ its derivative is $\int_D (\nabla h/W)\cdot\nabla\eta\,dx\,dy$.
- Integrating by parts gives stationarity under all these tests if and only if $\operatorname{div}(\nabla h/W)=0$ throughout $D$. Indeed, extend the compactly supported product $\eta\nabla h/W$ by zero: each partial derivative in its divergence integrates to zero by one-variable integration along lines. If the continuous divergence of $\nabla h/W$ had a strict sign near a point, a nonnegative bump positive there would give a nonzero pairing. For the upward unit normal and $b_{ij}=\langle X_{ij},N\rangle$, this divergence is $2H$, not $H$. Thus vertical tests suffice to detect minimality of a graph.
- Clearing the positive denominator $W^3$ gives $(1+h_y^2)h_{xx}-2h_xh_yh_{xy}+(1+h_x^2)h_{yy}=0$. It is this equation, rather than the linear Laplace equation on the height, that applies in horizontal coordinates.
- On $Q=(-\pi/2,\pi/2)^2$, the level equation $e^z\cos x=\cos y$ has the single height $h=\log(\cos y/\cos x)$. Its graph is embedded by projection onto $Q$. The slopes $(\tan x,-\tan y)$ give $h_{xy}=0$, $h_{xx}=\sec^2 x$ and $h_{yy}=-\sec^2 y$, so the two pure-derivative terms cancel.
- At an interior point of an $x=\pm\pi/2$ side the height tends to $+\infty$; on the open $y=\pm\pi/2$ sides it tends to $-\infty$. At each corner the ratio of the two cosines can tend to any prescribed positive number. The finite limits there fill a vertical line in the closure, not in the graph over $Q$.

## Depends on

- [Area variation with the boundary held fixed](area-variation.md)
- [Smooth compactly supported test functions](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Interchanging the coordinate integrations](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): Fubini first identifies the plane integral of each compactly supported partial derivative with its iterated integral; choose the order with the differentiated variable innermost, where the fundamental theorem of calculus applies.
- [Smooth localised test functions](../../../../Analysis/distributions/test-function-partition-of-unity.md) (apply the construction to a one-point compact set in a sign neighbourhood)

## Notes

A minimal surface need not be least in area. For **graphs over the same domain with the same boundary heights**, however, a smooth solution of the height equation is the unique least-area graph. Here is an area comparison that also explains equality.

Let $D$ be a bounded connected smooth planar domain. Suppose $h$ is smooth on a neighbourhood of its closure and solves the height equation in $D$. Compare it with any smooth height $v$ on the closure with $v=h$ on the boundary. Write $W_h=\sqrt{1+|\nabla h|^2}$ and $N_h=(-\nabla h,1)/W_h$ for the area density and upward unit normal; define $W_v,N_v$ likewise, pairing the two normals over the **same base point**. Then

$$
A(v)-A(h)=\frac12\int_D W_v\,|N_v-N_h|^2\,dx\,dy.
$$

Indeed $W_v N_v\cdot N_h=(1+\nabla v\cdot\nabla h)/W_h$. Subtract $W_h$: the integral of the resulting term $\nabla(v-h)\cdot\nabla h/W_h$ vanishes by integration by parts, since the flux has zero divergence and $v-h$ has zero boundary trace. The identity follows from $1-N_v\cdot N_h=|N_v-N_h|^2/2$. In equality the continuous nonnegative integrand vanishes everywhere. Dividing the horizontal components of each normal by its positive vertical component recovers the negative gradient, so $v-h$ is constant and its boundary value makes it zero. For Scherk’s height this applies on any smoothly bounded subdomain compactly contained in the open square, not on the full square with finite boundary data. The comparison assumes a solution; it is not an existence theorem for prescribed boundary heights or a comparison with all spanning surfaces.

## Sources

- The mathlib Community, [Fubini’s product-integral formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L438-L468), for the passage from planar measure to the two possible orders of integration.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.5, pp. 336–338, equation (62); p. 340, example (4). The boundary limits follow from the height formula on the indicated open square. The fixed-boundary area difference in the Notes is derived here from that flux equation; it is not stated in the course.
- Otis Chodosh, [*Introduction to Minimal Surfaces*, Theorem 18.1, pp. 50–51](https://web.stanford.edu/~ochodosh/Math286-min-surf.pdf#page=50) (Stanford Math 286, Winter 2025), proves fixed-boundary minimisation by calibration. For graphs with equal boundary heights, the weighted discrepancy between their upward normals is the finite remainder computed in these Notes.
