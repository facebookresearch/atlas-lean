# From a spherical path to a space curve

Prescribing velocity is simpler than prescribing a frame. Give a point on the unit sphere for each value of distance travelled and integrate: the result has the prescribed tangent even if that tangent sometimes stands still. For a repeating tangent pattern, the obstruction to closing up is a displacement vector. Its vanishing depends on how much time the pattern spends in each direction, not just which directions appear.

## Expansion

- For smooth $U:I\to S^2$, a time $s_0\in I$ and $p\in\mathbb R^3$, the unique curve with initial point $p$ and derivative $U$ is $r(s)=p+\int_{s_0}^s U(u)\,du$. It has unit speed and curvature $\|U'\|$, including at zeros of $U'$.
- If $U$ is smooth and $L$-periodic on the real line, $L>0$, the displacement $r(s+L)-r(s)$ is the same at every $s$: it is the integral of $U$ over one period. The primitive is $L$-periodic exactly when that integral is zero.
- For a smooth arc on $[0,L]$, agreement of the endpoints alone does not make a smooth periodic traversal. In addition to zero displacement its velocity and all derivatives of velocity must match at the ends.
- A closed unit-speed traversal with no parallel tangents at distinct parameter classes exists. It suffices to integrate a smooth embedded spherical loop missing its antipodal image, with the time measure chosen to give vector mean zero; injectivity rules out equal directions, avoidance of antipodes rules out opposite ones.
- For smooth nonnegative $k$ on $[0,L]$ and any $\varepsilon>0$, there is a unit-speed arc with $\kappa=k$ and endpoint distance greater than $L-\varepsilon$. Let its tangent follow a small circle near a pole at spherical speed $k$; the projection of the displacement on the polar axis can approach $L$.
- A smooth regular curve on a real interval with $\kappa\le1$ is a pointwise limit of smooth regular curves of constant curvature one on that same interval. In distance time, approximate the spherical tangent by smooth spherical paths of speed one and integrate from a fixed starting point. Composing the resulting unit-speed curves with the original length clock restores the original parameter and preserves their curvature; no convergence of curvatures is asserted.

## Depends on

- [The speed of the spherical tangent](bending.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Exs. 3.7–3.8, pp. 30–31, Ex. 3.25, p. 38, and hints pp. 188–189 (approximation, closure and endpoint separation).
- Mohammad Ghomi and Bruce Solomon, [*Skew loops and quadric surfaces*](https://doi.org/10.1007/PL00012441), Comment. Math. Helv. 77 (2002), 767–782; [open author version](https://arxiv.org/pdf/math/0205222v2), §2, Note 2.1(ii) and Lemma 2.2, p. 2, and §4, Prop. 4.1, pp. 7–10 (the tangent-direction test, openness at nonzero curvature, and existence of skew loops).
