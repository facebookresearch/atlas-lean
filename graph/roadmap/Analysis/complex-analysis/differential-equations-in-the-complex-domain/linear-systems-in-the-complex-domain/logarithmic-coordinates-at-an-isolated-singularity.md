# A linear system near an isolated singularity in logarithmic coordinates

Let $a\in\mathbb C$ and $\varepsilon>0$, and let $A$ be a holomorphic $n\times n$ matrix function on $0<|z-a|<\varepsilon$. On the half-plane $H=\{\zeta\in\mathbb C: \operatorname{Re}\zeta<\log\varepsilon\}$ put $B(\zeta)=e^{\zeta}A(a+e^{\zeta})$. Then $B$ is holomorphic on $H$ and $B(\zeta+2\pi i)=B(\zeta)$. If $\omega$ is a holomorphic solution of $\omega'=B(\zeta)\omega$ on $H$, then

$$
w(z)=\omega\bigl(\log(z-a)\bigr),
$$

with the principal logarithm, solves $w'=A(z)w$ on the slit disc $S=\{z: 0<|z-a|<\varepsilon,\ z-a\notin(-\infty,0]\}$; conversely, for every solution $w$ on $S$ the function $\omega(\zeta)=w(a+e^{\zeta})$ solves $\omega'=B(\zeta)\omega$ on the strip $\{\zeta\in H: -\pi<\operatorname{Im}\zeta<\pi\}$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Analytic initial-value problem in the complex domain](../analytic-initial-value-problem.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, (4.88)–(4.89), p. 132, and the proof of Theorem 4.8, p. 132 (the change of coordinates $\zeta=\log z$ turns the system into one of period $2\pi i$ on a half-plane).
