# Derivative bound for increments of a Hilbert-space-valued curve

**Lemma (Teschl, §5.1, Problem 5.2).** Let $H$ be a separable complex Hilbert space and let $\psi:\mathbb R\to H$ be differentiable in norm at every real time. For $s\le t$, put $M=\sup_{\tau\in[s,t]}\lVert\psi'(\tau)\rVert$. Then

$$
\lVert\psi(t)-\psi(s)\rVert\le M(t-s).
$$

**Proof.** If $s=t$, both sides are zero. If $s<t$ and $M=+\infty$, the bound is automatic. Otherwise fix $\widetilde M>M$ and define the continuous real-valued function

$$
f(\tau)=\lVert\psi(\tau)-\psi(s)\rVert-\widetilde M(\tau-s),\qquad \tau\in[s,t].
$$

Since $f(s)=0$, the closed set of points in $[s,t]$ where $f\le 0$ is nonempty and has a largest point $\tau_0$. If $\tau_0<t$, norm differentiability and $\lVert\psi'(\tau_0)\rVert\le M<\widetilde M$ give $\lVert\psi(\tau_0+h)-\psi(\tau_0)\rVert<\widetilde M h$ for all sufficiently small $h>0$ with $\tau_0+h\le t$. The triangle inequality then gives

$$
f(\tau_0+h)\le f(\tau_0)+\lVert\psi(\tau_0+h)-\psi(\tau_0)\rVert-\widetilde M h<0,
$$

contradicting the choice of $\tau_0$. Thus $f(t)\le 0$. Letting $\widetilde M$ decrease to $M$ gives the bound.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.1, Problem 5.2 and its hint, p. 148; §1.2, p. 48 (separability convention).
