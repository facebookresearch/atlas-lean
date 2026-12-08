# Fixed-window incremental encoder speed estimate

The fixed-window speed estimate divides the change between two calibrated encoder angle readings, taken a fixed time $T$ apart, by $T$. It is the basic interval-average speed measurement for the benchtop positioning stage. It is measured in radians per second.

## Setting

Work with the benchtop positioning stage described in [Benchtop positioning stage with a geared DC motor and incremental encoder](benchtop-positioning-stage-model.md). Let $\theta:\mathbb{R}\to\mathbb{R}$ be the true angle, in radians, of the shaft that carries the incremental encoder. The angle is unwrapped: it is a real number and is not reduced modulo $2\pi$. The data are as follows.

- $N\in\mathbb{Z}$ with $N\ge 1$ is the number of decoded counts per mechanical revolution of that shaft, after quadrature decoding. One count therefore corresponds to the angle $2\pi/N$.
- $T\in\mathbb{R}$ with $T>0$ is the sampling window, in seconds.
- $t_j = t_0 + jT$ for $j\in\mathbb{Z}$ are the sampling instants. Here $t_0\in\mathbb{R}$ is fixed.
- $c_j\in\mathbb{Z}$ is the unwrapped count read at time $t_j$. It is a cumulative signed integer and is not reduced modulo $N$.

**Calibrated nearest-count hypothesis.** The count origin is calibrated so that, at every sampling instant, $c_j$ is a nearest integer to $N\theta(t_j)/(2\pi)$:

$$
\left| c_j - \frac{N\,\theta(t_j)}{2\pi} \right| \le \frac{1}{2} \qquad \text{for all } j\in\mathbb{Z}.
$$

At a half-tie, where $N\theta(t_j)/(2\pi)\in\mathbb{Z}+\tfrac12$, either of the two nearest integers is allowed. No particular rounding rule is assumed.

**No-alias hypothesis.** The counter does not miss or add counts between samples. Because the counts are unwrapped, a revolution boundary also introduces no jump of $\pm N$. The same angular zero is used at both samples. The difference $c_k-c_{k-1}$ is never corrupted by a multiple of $N$ or by lost edges.

## Definition

The **calibrated encoder angle** at sample $j$ is

$$
q_j = \frac{2\pi}{N}\,c_j \quad \text{(radians)}.
$$

By the nearest-count hypothesis, the angle quantization error is at most half a count:

$$
\left| q_j - \theta(t_j) \right| \le \frac{\pi}{N}.
$$

For $k\in\mathbb{Z}$, the **fixed-window incremental encoder speed estimate** over the window $[t_{k-1},t_k]$ is

$$
\hat{\omega}_k = \frac{q_k - q_{k-1}}{T} = \frac{2\pi}{N\,T}\,\bigl(c_k - c_{k-1}\bigr).
$$

The denominator $NT$ is nonzero because $N\ge 1$ and $T>0$. The estimate $\hat{\omega}_k$ is measured in radians per second. It takes values in the lattice $\tfrac{2\pi}{NT}\mathbb{Z}$, so its resolution is $2\pi/(NT)$ rad/s.

## Depends on

- [Benchtop positioning stage with a geared DC motor and incremental encoder](benchtop-positioning-stage-model.md)

## Proof depends on

None.

## Sources

- Merry, van de Molengraft and Steinbuch, [“Velocity and Acceleration Estimation for Optical Incremental Encoders”](https://folk.ntnu.no/skoge/prost/proceedings/ifac2008/data/papers/2571.pdf) (2008), §2. Use centered calibrated readings and count after quadrature decoding.
