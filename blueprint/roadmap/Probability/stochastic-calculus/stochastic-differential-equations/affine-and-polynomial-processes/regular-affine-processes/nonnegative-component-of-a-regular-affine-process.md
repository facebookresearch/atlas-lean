# The nonnegative component of a regular affine process

Let $X = (Y, Z)$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with $m \ge 1$, laws $(\mathbb P^x)_{x \in D}$ and exponents $\phi$, $\psi$. Then
for every $z \in \mathbb{R}^n$ the process $Y$ under the family $(\mathbb P^{(y, z)})_{y \in \mathbb{R}_+^m}$ is a regular affine Markov process with state space $\mathbb{R}_+^m$, and its law under
$\mathbb P^{(y, z)}$ does not depend on $z$: its transition kernels are $\bar p_t(y, \cdot) = p_t((y, z), \cdot \times \mathbb{R}^n)$, and

$$
\mathbb E^{(y, z)}\bigl[e^{\langle v, Y_t\rangle}\bigr] = e^{\phi(t, (v, 0)) + \langle\psi_Y(t, (v, 0)), y\rangle}\qquad\text{for } t \ge 0,\ v \in i\mathbb{R}^m,\ y \in \mathbb{R}_+^m,\ z \in \mathbb{R}^n,
$$

where $Y_t = \Delta$ on $\{X_t = \Delta\}$ and $e^{\langle v, \Delta\rangle} = 0$.

## Depends on

- [Regular affine process](regular-affine-process.md)

## Proof depends on

- [Characterization of regular affine processes](characterization-of-regular-affine-processes.md)

## Proof outline

The source states this as Corollary 2.9 of the characterization. A proof must establish, as derived arguments: that $\psi_Z(t, (v, 0)) = e^{\beta_Zt}\cdot 0 = 0$ by the
characterization's formula for $\psi_Z$, which removes the dependence on $z$ from the displayed transform; that the kernels $\bar p_t$ satisfy the Chapman–Kolmogorov equations and
the Markov property for $Y$, because the conditional transform of $Y_{t+s}$ given $\mathcal F^0_t$ is a function of $Y_t$ alone; and regularity of $Y$, with stochastic continuity
inherited from $X$ and the right derivative at $t = 0$ given by $F$ and $R_Y$ at $(v, 0)$.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Corollary 2.9. Read in the publisher's open-access copy (Project Euclid).
