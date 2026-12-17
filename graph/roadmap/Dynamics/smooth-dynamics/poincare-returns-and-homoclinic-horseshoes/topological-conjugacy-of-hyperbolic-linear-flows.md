# Topological conjugacy of hyperbolic linear flows

Two hyperbolic linear flows on the same space are topologically conjugate as soon as their stable subspaces have the same dimension.

For a real $n\times n$ matrix $C$ with no eigenvalue on the imaginary axis and a complex number $\lambda$, let $G_\lambda(C)=\ker_{\mathbb C}(C-\lambda I)^n\subseteq\mathbb C^n$ be its generalized eigenspace (zero unless $\lambda$ is an eigenvalue), and put

$$
E^s(C)=\mathbb R^n\cap\bigoplus_{\operatorname{Re}\lambda<0}G_\lambda(C),\qquad E^u(C)=\mathbb R^n\cap\bigoplus_{\operatorname{Re}\lambda>0}G_\lambda(C).
$$

Nonreal eigenvalues of the real matrix $C$ come in conjugate pairs with equal real part, so $\mathbb R^n=E^s(C)\oplus E^u(C)$, and $\dim E^s(C)$ is the number of eigenvalues of $C$ with negative real part, counted with algebraic multiplicity. Let $A$ and $B$ be real $n\times n$ matrices, neither of which has an eigenvalue on the imaginary axis, with

$$
\dim E^s(A)=\dim E^s(B)
$$

(equivalently, $\dim E^u(A)=\dim E^u(B)$). Then there is a homeomorphism $h:\mathbb R^n\to\mathbb R^n$ such that

$$
h\bigl(e^{tA}x\bigr)=e^{tB}h(x)\qquad\text{for all }t\in\mathbb R\text{ and }x\in\mathbb R^n .
$$

## Remarks

The source's claims beyond the statement above. Teschl (§9.3, p. 266, before Theorem 9.10) states that two vector fields are locally topologically conjugate near hyperbolic equilibria if and only if the stable and the unstable subspaces of their linearizations have equal dimensions, and reduces that claim to linear flows through the [Hartman–Grobman theorem for flows](hartman-grobman-theorem-for-flows.md) and the transitivity of topological conjugacy; the theorem above is the sufficiency for linear flows.

## Depends on

- [Flow of a bounded linear operator](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Return time to a transversal hypersurface](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=277), AMS Graduate Studies in Mathematics 140, author's preliminary version, §9.3, pp. 266–267, Theorem 9.10 and its proof (reduction to the case where every eigenvalue has negative real part, an adapted norm from Problem 3.48, and the hitting time of the unit sphere given by Lemma 6.9), with topological conjugacy of flows defined in (9.39), p. 266; the paragraph before Theorem 9.10 for the combination with Theorem 9.9.
