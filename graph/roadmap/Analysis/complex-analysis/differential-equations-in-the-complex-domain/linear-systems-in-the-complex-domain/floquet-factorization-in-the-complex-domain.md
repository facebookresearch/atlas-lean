# Floquet factorization of a periodic linear system in the complex domain

Let $H\subseteq\mathbb C$ be a simply connected domain with $H+2\pi i=H$, let $B:H\to\mathbb C^{n\times n}$ be holomorphic with $B(\zeta+2\pi i)=B(\zeta)$ for every $\zeta\in H$, let $\zeta_0\in H$, and let $\Pi(\cdot,\zeta_0)$ be the [principal matrix solution](principal-matrix-solution.md) of $\omega'=B(\zeta)\omega$ at $\zeta_0$. Then there are a matrix $Q\in\mathbb C^{n\times n}$ and a holomorphic $P:H\to\mathbb C^{n\times n}$ with $P(\zeta+2\pi i)=P(\zeta)$ for every $\zeta\in H$ and $P(\zeta_0)=I$, such that

$$
\Pi(\zeta,\zeta_0)=P(\zeta)\,\exp\bigl((\zeta-\zeta_0)Q\bigr)\qquad(\zeta\in H),
$$

where $\exp$ is the [matrix exponential](../matrix-exponential.md). One may take for $Q$ any matrix with $\exp(2\pi i\,Q)=\Pi(\zeta_0+2\pi i,\zeta_0)$.

## Depends on

- [Principal matrix solution of a complex linear system](principal-matrix-solution.md)
- [Exponential of a complex square matrix](../matrix-exponential.md)

## Proof depends on

- [Existence of matrix logarithms](../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/matrix-logarithm-existence.md): part 1, applied to the monodromy matrix $\Pi(\zeta_0+2\pi i,\zeta_0)$, which is invertible with inverse $\Pi(\zeta_0,\zeta_0+2\pi i)$.

## Related topics

- [Floquet's theorem](../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/floquet-s-theorem.md): the real-time analogue.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, proof of Theorem 4.8, p. 132 (the system in logarithmic coordinates has period $2\pi i$ and the result follows as in the proof of Floquet's theorem), with §3.6, (3.119)–(3.125) and Theorem 3.15, pp. 91–92.
