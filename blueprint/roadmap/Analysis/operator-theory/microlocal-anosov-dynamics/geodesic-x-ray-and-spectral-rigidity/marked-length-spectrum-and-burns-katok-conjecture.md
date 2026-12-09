# Marked length spectrum and the Burns–Katok rigidity conjecture

For a closed smooth Riemannian manifold $(M, g)$ with Anosov geodesic flow, the marked length spectrum $\mathcal{L}_g$ assigns to every nontrivial free homotopy class $c \in \mathcal{C}$ the length of the unique closed $g$-geodesic in $c$, and two metrics are marked-length-spectrum equivalent when their marked length spectra coincide.

Let $M$ be a closed connected smooth manifold of dimension $n \ge 2$, and let $\mathcal{C}$ denote the set of nontrivial free homotopy classes of continuous loops $S^1 \to M$ (equivalently, nontrivial conjugacy classes in $\pi_1(M)$). When $g$ is a smooth Riemannian metric on $M$ with Anosov geodesic flow (in particular, any metric of strictly negative sectional curvature), every nontrivial free homotopy class $c \in \mathcal{C}$ contains a unique closed $g$-geodesic $\gamma_c$ (up to reparametrization), of length $\ell_g(\gamma_c) > 0$. The **marked length spectrum** of $(M, g)$ is defined as the function

$$
\mathcal{L}_g : \mathcal{C} \longrightarrow (0, \infty), \qquad \mathcal{L}_g(c) := \ell_g(\gamma_c).
$$

Two Anosov metrics $g_1, g_2$ on $M$ are defined to be **marked-length-spectrum equivalent** when $\mathcal{L}_{g_1}(c) = \mathcal{L}_{g_2}(c)$ for all $c \in \mathcal{C}$, and **isotopically isometric** when there exists a smooth diffeomorphism $\psi : M \to M$ isotopic to the identity such that $\psi^* g_2 = g_1$.

## Remarks

- **Burns–Katok conjecture (1985; open in dimension $n \ge 3$):** Burns and Katok (1985, Problem 3.1) conjectured that two smooth metrics of strictly negative sectional curvature on a closed manifold $M$ with $\mathcal{L}_{g_1} = \mathcal{L}_{g_2}$ must be isotopically isometric. This conjecture is settled globally in dimension $n = 2$ (Otal 1990; Croke 1990) and locally in every dimension $n \ge 2$ (Guillarmou–Lefeuvre 2019).

## Depends on

- [Shortest geodesics in a free homotopy class](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/shortest-geodesics-in-a-free-homotopy-class.md)
- [Geodesic flows on negatively curved manifolds are contact Anosov](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)

## Proof depends on

None.

## Sources

- K. Burns and A. Katok, *Manifolds with non-positive curvature*, Ergodic Theory Dynam. Systems 5 (1985), no. 2, 307–317, Problem 3.1, [DOI: 10.1017/S0143385700002935](https://doi.org/10.1017/S0143385700002935).
- C. Guillarmou and T. Lefeuvre, *The marked length spectrum of Anosov manifolds*, Ann. of Math. (2) 190 (2019), no. 1, 321–344, §1, [DOI: 10.4007/annals.2019.190.1.6](https://doi.org/10.4007/annals.2019.190.1.6).
