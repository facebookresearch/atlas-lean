# Frozen-field integral representation of an Euler polygon

**Lemma (Teschl, §2.7, (2.74), p. 56).** Let $U\subseteq\mathbb R\times\mathbb R^n$ be open, let $(a,z)\in U$, and take $r,T>0$ such that the closed cylinder $Q=[a,a+T]\times\{y\in\mathbb R^n:\|y-z\|\le r\}$ lies in $U$. Suppose $f:U\to\mathbb R^n$ is continuous on $Q$. Put $M=\max_{(s,y)\in Q}\|f(s,y)\|$ and $b=\min\{T,r/M\}$, with $b=T$ if $M=0$.

For $h>0$, let $P_h$ be the Euler polygon for $f$ starting at $(a,z)$, with mesh times $t_j=a+jh$ for nonnegative integers $j$. On $[a,a+b)$ define the piecewise constant function $F_h$ by

$$
F_h(s)=f(t_j,P_h(t_j))\qquad\text{when }t_j\le s<t_{j+1}.
$$

The value of $F_h$ at $a+b$ does not affect the integral. For every $t\in[a,a+b]$,

$$
P_h(t)=z+\int_a^t F_h(s)\,ds.
$$

**Proof.** Confinement puts each sampled point $(t_j,P_h(t_j))$ in $Q$. On each mesh interval the affine interpolation has slope $f(t_j,P_h(t_j))$ by (2.69), so integrating that constant over the portion of the interval before $t$ gives the polygon's displacement on that portion. The displacements telescope from $P_h(a)=z$ to $P_h(t)$, including the final partial step if $t$ is between mesh points. This is the cutoff sum in (2.74).

## Depends on

- [Euler polygon of an initial value problem](euler-polygon.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Confinement and slope bound for Euler polygons](confinement-and-slope-bound-for-euler-polygons.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, (2.69), p. 54, (2.71)–(2.72), p. 55, and (2.74), p. 56; §2.2, (2.16) and the convention following it, p. 37.
