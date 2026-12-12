# First-order equations with a simple pole

Let $r>0$ and let $p$ be holomorphic on $0<|z|<r$. The equation $u'+p(z)u=0$ has a solution of the form

$$
u(z)=z^{\alpha}h(z),\qquad h(z)=\sum_{j\ge0}h_jz^j,\quad h_0=1,
$$

on a slit neighbourhood of $0$ (principal branch of $z^{\alpha}$), with $\alpha\in\mathbb C$ and $h$ holomorphic near $0$, if and only if $zp(z)$ extends holomorphically to $0$, that is, $p$ has at most a simple pole at $0$. In that case $\alpha=-\lim_{z\to0}zp(z)$, and the Taylor series of $h$ and the Laurent series of $p$ at $0$ have the same radius of convergence.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Laurent expansion on an annulus](../../cauchy-theory/laurent-expansion.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.2, Lemma 4.4 and its proof, p. 117, with the branch (4.23), p. 116.
