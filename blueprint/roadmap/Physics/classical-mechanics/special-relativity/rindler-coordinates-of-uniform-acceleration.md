# Rindler coordinates of a uniformly accelerated frame

Rindler coordinates cover the wedge $x > c|t|$ of Minkowski space by hyperbolas of constant proper acceleration. In them the metric is $-\rho^2 d\eta^2 + d\rho^2$ plus the transverse part, boosts act as shifts of $\eta$, and the null half-planes $x = c|t| > 0$ (with arbitrary transverse coordinates) are the future and past horizons of the wedge.

Let $c > 0$ and let Minkowski space $\mathbb{R}^{1,3}$ carry the metric $ds^2 = -c^2 dt^2 + dx^2 + dy^2 + dz^2$. The *Rindler wedge* is $W = \{ (t, x, y, z) : x > c|t| \}$, and *Rindler coordinates* $(\eta, \rho, y, z) \in \mathbb{R} \times (0, \infty) \times \mathbb{R}^2$ are defined by

$$
c t = \rho \sinh \eta, \qquad x = \rho \cosh \eta .
$$

1. The map $(\eta, \rho, y, z) \mapsto (t, x, y, z)$ is a $C^\infty$ diffeomorphism onto $W$, with inverse $\rho = \sqrt{x^2 - c^2 t^2}$, $\eta = \operatorname{artanh}(c t / x)$.
2. In these coordinates $ds^2 = -\rho^2\, d\eta^2 + d\rho^2 + dy^2 + dz^2$.
3. For fixed $\rho_0 > 0$ and $(y_0, z_0)$, the curve $\eta \mapsto (\eta, \rho_0, y_0, z_0)$ is a timelike worldline with proper time $\tau = \rho_0 \eta / c$ and constant proper acceleration of magnitude $c^2 / \rho_0$.
4. The [standard boost](time-dilation-length-contraction-and-simultaneity.md) with speed $v = c\tanh\theta$, written in rapidity form $c t' = c t \cosh\theta - x \sinh\theta$, $x' = x \cosh\theta - c t \sinh\theta$, maps $W$ to itself and acts by $\eta \mapsto \eta - \theta$, with $\rho$, $y$, $z$ fixed.
5. No future-directed causal curve starting at an event with $x \le c t$ meets $W$. Hence an observer of part 3 receives no signal from the region $x \le ct$. Its boundary is the null hyperplane $x = ct$, and the part $x = ct > 0$ of it, which bounds $W$, is the future horizon of the wedge.

## Depends on

- [Time dilation, length contraction and the relativity of simultaneity](time-dilation-length-contraction-and-simultaneity.md): the standard boost acting in part 4

## Proof depends on

None.

## Expansion

Parts 1 and 2: $(x, ct)$ are hyperbolic polar coordinates, and $-c^2 dt^2 + dx^2 = -\rho^2 d\eta^2 + d\rho^2$ follows from $\cosh^2 - \sinh^2 = 1$. Part 3: along the curve $d\eta/d\tau = c/\rho_0$, the four-velocity is $U = c(\cosh\eta, \sinh\eta)$ in $(ct, x)$ components, and $dU/d\tau = (c^2/\rho_0)(\sinh\eta, \cosh\eta)$ has Minkowski norm $c^2/\rho_0$. Part 4 is the addition formula for hyperbolic functions. Part 5: along a future-directed causal curve $x - ct$ is non-increasing, since $|dx| \le c\,dt$. The wedge is the local model of a non-extremal horizon: near the horizon of a Schwarzschild black hole the metric takes this form, with $\eta = t/(4M)$ in geometric units ([Rindler limit near the Schwarzschild horizon](../../physical-cosmology/black-holes/rindler-limit-near-the-schwarzschild-horizon.md)).

## Sources

- David Tong, *General Relativity*, [chapter 1](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html), University of Cambridge lecture notes, §1.2.4, Eq. (1.26): the coordinates of a uniformly accelerated observer, which are those of part 1 with $\rho$ shifted by $c^2/a$ and $\eta = a\tau/c$.
- David Tong, *General Relativity*, [chapter 6](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html), University of Cambridge lecture notes, §6.1.2, Eqs. (6.259)–(6.260) and Figure 43: the same chart with $c = 1$, covering the region $X > |T|$, whose null boundary lines are the horizon.
- W. Rindler, "Kruskal Space and the Uniformly Accelerated Frame", *American Journal of Physics* 34 (1966), 1174–1178. [doi:10.1119/1.1972547](https://doi.org/10.1119/1.1972547)
- L. Susskind and A. Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, New York, 2023, ISBN 978-1-5416-0177-2, Lecture 1 (the equivalence principle and accelerated frames) and Lecture 7 (falling into a black hole; the near-horizon region as a Rindler wedge). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, General Relativity (Fall 2012), lecture 1, "The equivalence principle and tensor analysis". [lecture page](https://theoreticalminimum.com/courses/general-relativity/2012/fall/lecture-1)
