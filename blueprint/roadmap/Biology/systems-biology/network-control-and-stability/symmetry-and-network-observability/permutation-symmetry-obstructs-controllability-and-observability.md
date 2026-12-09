# Permutation symmetry obstructs controllability and observability

**Setting.** A linear (or linearized) network model with state $x \in \mathbb{R}^n$, input $u \in \mathbb{R}^p$ and measurement $y \in \mathbb{R}^q$:

$$\dot x = A x + B u, \qquad y = C x .$$

It is controllable iff the reachable subspace $\mathcal{R} = \operatorname{span}\{ A^k B : k = 0, \dots, n-1 \}$ equals $\mathbb{R}^n$, and observable iff the unobservable subspace $\mathcal{U} = \bigcap_{k=0}^{n-1} \ker (C A^k)$ is $\{0\}$ (Kalman rank conditions). A **symmetry** is a permutation matrix $P \ne I$ of the nodes (orthogonal, $P^\top = P^{-1}$) with

$$P A = A P .$$

**Theorem.**
1. If $P B = B$ (the input enters a set of nodes that $P$ maps to itself with equal gains), then $\mathcal{R} \subseteq \operatorname{Fix}(P) = \{ x : Px = x \}$, a proper subspace; the system is not controllable.
2. If $C P = C$ (the measured output is unchanged when the symmetric nodes are permuted), then $\{0\} \neq \operatorname{range}(P - I) \subseteq \mathcal{U}$; the system is not observable.

More generally, if $G$ is a group of such symmetries, the state space decomposes into isotypic components of the irreducible representations of $G$; each component is $A$-invariant, and in a symmetry-adapted orthonormal basis $\alpha$ the system takes block form $\hat A = \alpha^\dagger A \alpha = \operatorname{diag}(A_1, A_2, \dots)$, so any block whose rows of $\hat B = \alpha^\dagger B$ vanish is uncontrollable and any block whose columns of $\hat C = C\alpha$ vanish is unobservable.

## Sources

- A. J. Whalen, S. N. Brennan, T. D. Sauer and S. J. Schiff, "Observability and controllability of nonlinear networks: the role of symmetry", Physical Review X 5 (2015), 011005, Sections II and V (Eqs. (19)–(29)), <https://doi.org/10.1103/PhysRevX.5.011005>, PMCID: PMC6234006.
- H. Rubin and H. E. Meadows, "Controllability and observability in linear time-variable networks with arbitrary symmetry groups", Bell System Technical Journal 51 (1972), 507–542.
