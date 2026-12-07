# Mesh-independent contraction of the variational multigrid V-cycle

Under nested variational spaces, full elliptic regularity-and-approximation, and a properly scaled symmetric smoother, the symmetric multigrid V-cycle with $m \ge 1$ pre- and post-smoothing steps contracts in the energy norm uniformly in the number of levels.

Let $V_0 \subset V_1 \subset \dots \subset V_J$ be nested finite-dimensional spaces equipped with a symmetric positive-definite bilinear form $a(\cdot, \cdot)$ and level inner products $(\cdot, \cdot)_k$ defining SPD operators $A_k : V_k \to V_k$ by $(A_k u, v)_k = a(u, v)$, with $a$-orthogonal projections $P_{k-1} : V_k \to V_{k-1}$ and symmetric smoothers $R_k : V_k \to V_k$. Assume:

1. (**Smoother scaling**) there exists $\omega > 0$ independent of $k$ and $J$ such that $K_k = I - R_k A_k$ is nonnegative in the $a$-inner product and $(R_k v, v)_k \ge \omega \, \lambda_{\max}(A_k)^{-1} (v, v)_k$ for all $v \in V_k$;
2. (**Regularity-and-approximation property**) there exists $C_0 > 0$ independent of $k$ and $J$ such that for all $1 \le k \le J$ and all $v \in V_k$,

$$
a\bigl((I - P_{k-1}) v, v\bigr) \le \frac{C_0}{\lambda_{\max}(A_k)} \|A_k v\|_k^2.
$$

Then the symmetric V-cycle error-propagation operator $E_J$ with $m \ge 1$ pre- and post-smoothing steps satisfies $0 \le a(E_J v, v) \le \delta \, a(v, v)$ for all $v \in V_J$, where

$$
\delta = \frac{C}{C + 2 m} < 1,
$$

with $C > 0$ depending only on $C_0$ and $\omega$ (independent of the number of levels $J$ and mesh size $h_J$). The contraction is not a complexity bound: if in addition $\dim V_k$ grows geometrically in $k$, every level operation costs $O(\dim V_k)$ and $m$ is fixed, then each V-cycle costs $O(N)$ operations, $N = \dim V_J$, and reducing the energy error by a factor $\varepsilon$ takes $O(N \log(1/\varepsilon))$ operations.

## Depends on

- [Base mul Vec v Cycle](../base-mul-vec-v-cycle.md)

## Proof depends on

- [Base mul Vec v Cycle](../base-mul-vec-v-cycle.md)

## Expansion

A complete decomposition requires separate pages for: (1) the variational V-cycle recursion $E_k = K_k^m (I - P_{k-1} + P_{k-1} E_{k-1} P_{k-1}) K_k^m$ and symmetry/nonnegativity in the $a$-inner product; (2) the smoothing inequality $a(K_k^m (I - P_{k-1}) v, v) \le \dots$ derived from $0 \le K_k \le I$ and $(R_k v, v)_k \ge \omega \lambda_{\max}(A_k)^{-1} (v, v)_k$; (3) Bramble–Pasciak's level-by-level induction (or the Xu–Zikatanov identity for subspace corrections) showing $a(E_k v, v) \le \delta a(v, v)$ with $\delta = C / (C + 2m)$ independently of $k$; and (4) verification of the regularity-and-approximation inequality on $H^2$-regular elliptic FEM hierarchies.

## Sources

- [J. H. Bramble, *Multigrid Methods*, Pitman Research Notes in Math. 294, Longman / Chapman & Hall/CRC, 1993](https://doi.org/10.1201/9780203746332), Chapter 3, Theorem 3.2, pp. 26–32.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6, Section 6.6, pp. 165–170.
- [J. Xu and L. Zikatanov, The method of alternating projections and the method of subspace corrections in Hilbert space, *J. Amer. Math. Soc.* 15 (2002), 573–597](https://doi.org/10.1090/S0894-0347-02-00398-3), Theorem 4.2 and Section 4.4, pp. 587–592.
