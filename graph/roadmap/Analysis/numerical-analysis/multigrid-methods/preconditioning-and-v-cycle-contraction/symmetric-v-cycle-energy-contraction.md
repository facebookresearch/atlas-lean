# Level-independent energy contraction of the symmetric V-cycle

If the smoothers satisfy the improved smoothing assumptions and the energy projections satisfy the approximation property with the same constants on every level, the symmetric variational V-cycle with $m \ge 1$ pre- and post-smoothing steps contracts in the energy norm with rate $C/(C + 2m)$, independently of the number of levels.

Use the notation of the [symmetric variational V-cycle](symmetric-variational-v-cycle.md): nested subspaces $V_0 \subset \dots \subset V_J = V$ ($J \ge 0$) of a finite-dimensional real inner-product space with inner product $(\cdot, \cdot)$ and norm $\|\cdot\|$, a symmetric positive definite $A$ with energy inner product $(u, v)_A = (Au, v)$ and norm $\|\cdot\|_A$, the restricted operators $A_k$, the projections $P_k$ for $(\cdot, \cdot)_A$, symmetric nonsingular smoothers $R_k$, $m \ge 1$ smoothing steps, and the V-cycle error operators $E_k = I - B_k A_k$. For each smoothed level $1 \le k \le J$ with $V_k \ne \{0\}$, let $\rho_k$ be the largest eigenvalue of $A_k$; the exact-solve level $0$ needs no such parameter. Assume there are constants $c_s > 0$ and $c_a > 0$, the same for all levels, such that for every $1 \le k \le J$ with $V_k \ne \{0\}$ and every $v \in V_k$:

1. $(A_k v, v) \le (R_k^{-1} v, v)$;
2. $(R_k^{-1} v, v) \le c_s \rho_k (v, v)$;
3. $\|v - P_{k-1} v\|_A^2 \le c_a \rho_k^{-1} \|A_k v\|^2$.

Let $C = c_a c_s$ and $\delta = C/(C + 2m)$, so $0 < \delta < 1$. Then for every $0 \le k \le J$ and every $u \in V_k$,

$$
(E_k u, u)_A \le \delta \, (u, u)_A = \frac{C}{C + 2m} \, \|u\|_A^2 ,
$$

and the error operator of one V-cycle iteration satisfies $\|E_J\|_A \le \delta$, where $\|E_J\|_A$ is the operator norm for $\|\cdot\|_A$. The rate $\delta$ depends only on $c_a$, $c_s$ and $m$, not on $J$ or on the dimensions of the spaces $V_k$. For $J = 0$ the cycle is the exact solve and $E_0 = 0$, and on a level with $V_k = \{0\}$ the operator $E_k$ is the zero map.

## Depends on

- [Symmetric variational V-cycle](symmetric-variational-v-cycle.md)

## Proof depends on

- [Two-grid splitting of the V-cycle error operator](two-grid-splitting-of-the-v-cycle-error.md)
- [Energy estimate of the symmetric two-grid method](energy-estimate-of-the-symmetric-two-grid-method.md)

## Related topics

- [Mesh-independent two-grid multigrid contraction theorem](two-grid-mesh-independent-contraction.md)
- [Regularity-and-approximation property for finite element hierarchies under full elliptic regularity](approximation-property-under-full-elliptic-regularity.md): when the approximation property holds for finite element spaces.
- [Work of one V-cycle on a geometrically growing hierarchy](work-of-one-v-cycle-on-a-geometric-hierarchy.md): the contraction rate is not a cost bound; this page counts the work of one cycle.

## Sources

- L. Chen, *Recursive proofs for multigrid methods*, lecture notes, University of California, Irvine, dated 20 February 2014 and updated 6 May 2018, §2.3, the norm $\|u\|_{A^2} = \|Au\|$ in which the approximation property is written, p. 6; §5.2, Theorem 5.4 (inequality (31)) and its proof by induction on the levels, and the bound $\|E\|_A \le \delta$ stated after Exercise 5.5, p. 14. The notes print the first assumption of Theorem 5.4 as $(Au, v) \le (R^{-1} u, u)$; it is assumption (R) of §3.2, $(Au, u) \le (R^{-1} u, u)$, as stated above. The notes credit the induction to Braess and Hackbusch and to Bramble and Pasciak, cited next. <https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf>
- D. Braess and W. Hackbusch, A new convergence proof for the multigrid method including the V-cycle, *SIAM J. Numer. Anal.* 20 (1983), 967–975 (not read; unverified).
- J. H. Bramble and J. E. Pasciak, New convergence estimates for multigrid algorithms, *Math. Comp.* 49 (1987), 311–329 (not read; unverified).
- [J. H. Bramble, *Multigrid Methods*, Pitman Research Notes in Math. 294, Longman / Chapman & Hall/CRC, 1993](https://doi.org/10.1201/9780203746332), Chapter 3, Theorem 3.2, pp. 26–32 (not read; unverified).
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6, Section 6.6, pp. 165–170 (not read; unverified).
- [J. Xu and L. Zikatanov, The method of alternating projections and the method of subspace corrections in Hilbert space, *J. Amer. Math. Soc.* 15 (2002), 573–597](https://doi.org/10.1090/S0894-0347-02-00398-3), Theorem 4.2 and Section 4.4, pp. 587–592 (not read; unverified).
