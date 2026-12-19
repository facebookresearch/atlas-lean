# Symmetric variational V-cycle

The symmetric variational V-cycle on a hierarchy of nested subspaces replaces the exact coarse solve of the two-grid method by the same cycle on the next coarser space, recursively, with an exact solve on the coarsest space.

Let $V$ be a finite-dimensional real inner-product space with inner product $(\cdot, \cdot)$, let $A : V \to V$ be symmetric positive definite for $(\cdot, \cdot)$, write $(u, v)_A = (Au, v)$, and let $V_0 \subset V_1 \subset \dots \subset V_J = V$ be nested subspaces, $J \ge 0$. For each level $0 \le k \le J$:

- $A_k : V_k \to V_k$ is the restriction of $A$, defined by $(A_k u, v) = (Au, v)$ for all $u, v \in V_k$, so $A_J = A$;
- $Q_k : V \to V_k$ is the orthogonal projection for $(\cdot, \cdot)$, and $P_k : V \to V_k$ is the orthogonal projection for $(\cdot, \cdot)_A$;
- for $k \ge 1$, the *smoother* $R_k : V_k \to V_k$ is nonsingular and symmetric for $(\cdot, \cdot)$, and $S_k = I - R_k A_k$ is the smoothing operator on $V_k$.

For an integer $m \ge 1$, the number of pre-smoothing steps and also of post-smoothing steps, the *symmetric V-cycle* operators $B_k : V_k \to V_k$ are defined by the recursion

$$
B_0 = A_0^{-1}, \qquad I - B_k A_k = S_k^m \bigl(I - B_{k-1} Q_{k-1} A_k\bigr) S_k^m \quad (1 \le k \le J),
$$

with $Q_{k-1}$ restricted to $V_k$. The *V-cycle error operator* on level $k$ is $E_k = I - B_k A_k : V_k \to V_k$; in particular $E_0 = 0$. One V-cycle iteration for $Au = f$ is $u \mapsto u + B_J(f - Au)$, and its error operator is $E_J$. On level $k \ge 1$, the cycle applies $m$ smoothing steps with $R_k$, restricts the residual to $V_{k-1}$ by $Q_{k-1}$, applies $B_{k-1}$ in place of the exact coarse solve $A_{k-1}^{-1}$ of the two-grid method, adds the coarse correction through the inclusion $V_{k-1} \subset V_k$, and applies $m$ more smoothing steps with $R_k$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Two-grid iteration](../two-grid-iteration.md): the two-grid and multigrid iterations in matrix form.
- [Galerkin coarse-grid operator for the one-dimensional model problem](../galerkin-coarse-grid-operator-for-the-one-dimensional-model-problem.md)

## Sources

- L. Chen, *Recursive proofs for multigrid methods*, lecture notes, University of California, Irvine, dated 20 February 2014 and updated 6 May 2018, §1.1 (the recursive multigrid subroutine), §1.2 (the operators $Q_H$, $A_H$, $P_H$, the error operator $E = I - BA$ and the recursion for $B_k$, with the symmetric choice of equal pre- and post-smoothers and $m_1 = m_2$) and Table 1, pp. 2–3, 19. <https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf>
