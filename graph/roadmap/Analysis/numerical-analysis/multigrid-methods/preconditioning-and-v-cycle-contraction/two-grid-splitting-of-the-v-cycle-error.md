# Two-grid splitting of the V-cycle error operator

The error operator of the symmetric variational V-cycle on a level is the two-grid error operator plus a smoothed copy of the coarser V-cycle error operator, and it is symmetric in the energy inner product.

Use the notation of the [symmetric variational V-cycle](symmetric-variational-v-cycle.md): nested subspaces $V_0 \subset \dots \subset V_J = V$, the energy inner product $(u, v)_A = (Au, v)$, the restricted operators $A_k$, the projections $Q_k$ (for $(\cdot, \cdot)$) and $P_k$ (for $(\cdot, \cdot)_A$), symmetric nonsingular smoothers $R_k$ with $S_k = I - R_k A_k$, $m \ge 1$ smoothing steps, and the V-cycle error operators $E_k = I - B_k A_k$. For $1 \le k \le J$, let

$$
E_k^{\mathrm{TG}} = S_k^m (I - P_{k-1}) S_k^m : V_k \to V_k
$$

be the error operator of the symmetric two-grid method that solves the coarse problem on $V_{k-1}$ exactly, with $P_{k-1}$ restricted to $V_k$. Then for $1 \le k \le J$:

1. $A_{k-1} P_{k-1} v = Q_{k-1} A_k v$ for all $v \in V_k$;
2. $I - B_{k-1} Q_{k-1} A_k = (I - P_{k-1}) + E_{k-1} P_{k-1}$ on $V_k$, and hence

    $$
    E_k = E_k^{\mathrm{TG}} + S_k^m E_{k-1} P_{k-1} S_k^m ;
    $$

3. $S_k^m$ and $E_k$ are symmetric for $(\cdot, \cdot)_A$, and for all $u \in V_k$,

    $$
    (E_k u, u)_A = (E_k^{\mathrm{TG}} u, u)_A + \bigl(E_{k-1} P_{k-1} S_k^m u,\ P_{k-1} S_k^m u\bigr)_A .
    $$

## Depends on

- [Symmetric variational V-cycle](symmetric-variational-v-cycle.md)

## Proof depends on

- [Symmetric variational V-cycle](symmetric-variational-v-cycle.md)

## Sources

- L. Chen, *Recursive proofs for multigrid methods*, lecture notes, University of California, Irvine, dated 20 February 2014 and updated 6 May 2018, §1.2, the relation $A_H P_H = Q_H A$, the two-grid error operator (3), the relation $D_H - C_H = E_H P_H$ and identity (4), p. 3; §1.3, the symmetric V-cycle error operator, p. 4; proof of Theorem 5.4 and the remark after Exercise 5.5 (symmetry of $S^m$ and $E$ for $(\cdot, \cdot)_A$, and the identity for $(Eu, u)_A$), p. 14. <https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf>
