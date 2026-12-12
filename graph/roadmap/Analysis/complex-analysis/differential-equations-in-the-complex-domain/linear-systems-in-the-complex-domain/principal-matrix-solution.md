# Principal matrix solution of a complex linear system

Let $\Omega\subseteq\mathbb C$ be a simply connected domain, let $A:\Omega\to\mathbb C^{n\times n}$ be holomorphic and let $z_0\in\Omega$. The principal matrix solution of $w'=A(z)w$ at $z_0$ is the holomorphic matrix function $\Pi(\cdot,z_0):\Omega\to\mathbb C^{n\times n}$ with

$$
\partial_z\Pi(z,z_0)=A(z)\,\Pi(z,z_0)\quad(z\in\Omega),\qquad \Pi(z_0,z_0)=I ,
$$

whose $k$-th column is the solution on $\Omega$ with initial value the $k$-th standard basis vector at $z_0$. The solution with value $v$ at $z_0$ is then $w(z)=\Pi(z,z_0)\,v$.

## Depends on

- [Global analytic solutions of linear systems on a simply connected domain](../global-solutions-of-analytic-linear-systems.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, (4.86), p. 131.
