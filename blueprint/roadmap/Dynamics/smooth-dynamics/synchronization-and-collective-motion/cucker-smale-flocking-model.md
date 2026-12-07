# Cucker–Smale flocking model

For $N \ge 2$ agents moving in $\mathbb{R}^d$ ($d \ge 1$) with positions $x_i(t)$ and velocities $v_i(t)$, the **Cucker–Smale flocking model** aligns velocities through symmetric distance-dependent pairwise communication weights $\psi(\|x_j - x_i\|_2)$ with coupling strength $\lambda > 0$.

## Definition

Let $N \ge 2$, $d \ge 1$, $\lambda > 0$, and let $\psi : [0, \infty) \to (0, \infty)$ be a bounded, nonincreasing, locally Lipschitz communication weight function; the canonical Cucker–Smale choice is

$$
\psi(r) = \frac{1}{(1 + r^2)^{\beta / 2}} \qquad (\beta \ge 0).
$$

The **continuous-time Cucker–Smale system** on $(\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$ is

$$
\frac{dx_i}{dt} = v_i, \qquad \frac{dv_i}{dt} = \frac{\lambda}{N} \sum_{j=1}^N \psi\bigl(\|x_j - x_i\|_2\bigr)\, (v_j - v_i) \qquad (1 \le i \le N).
$$

Because $\psi$ is symmetric in $(i, j)$, the mean velocity $\bar{v} = \frac{1}{N} \sum_{i=1}^N v_i(t)$ is conserved in time, and the center of mass moves linearly as $\bar{x}(t) = \bar{x}(0) + \bar{v} t$. Define the $L^2$ position and velocity fluctuation norms

$$
X(t) = \left(\sum_{i=1}^N \|x_i(t) - \bar{x}(t)\|_2^2\right)^{1/2}, \qquad V(t) = \left(\sum_{i=1}^N \|v_i(t) - \bar{v}\|_2^2\right)^{1/2}.
$$

A global solution exhibits **asymptotic flocking** if the velocities align ($\lim_{t \to \infty} V(t) = 0$) and the spatial configuration stays uniformly bounded ($\sup_{t \ge 0} X(t) < \infty$).

## Depends on

- [Smooth dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)

## Proof depends on

None.

## Sources

- F. Cucker and S. Smale, ["Emergent behavior in flocks"](https://doi.org/10.1109/TAC.2007.895842), *IEEE Transactions on Automatic Control* 52 (2007), no. 5, 852–862, Section I–II.
- S.-Y. Ha and J.-G. Liu, ["A simple proof of the Cucker–Smale flocking dynamics and mean-field limit"](https://doi.org/10.4310/CMS.2009.v7.n2.a2), *Communications in Mathematical Sciences* 7 (2009), no. 2, 297–325, Section 2.
