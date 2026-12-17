# Invariant manifolds tangent to non-resonant invariant subspaces of a map

Near a fixed point of a smooth map on a Banach space, every invariant subspace of the linearization on which the linear part contracts, and whose spectrum avoids a finite list of resonances with the complementary block, is tangent to an invariant manifold, given by a parameterization $K$ that semi-conjugates the map to a polynomial $R$.

Let $X$ be a real or complex Banach space, let $U \subseteq X$ be open with $0 \in U$, let $r \in \mathbb{N} \cup \{\infty, \omega\}$ (where $C^\omega$ means analytic), and let $F : U \to X$ be a $C^r$ map with $F(0) = 0$. Put $A = DF(0)$ and $N(x) = F(x) - Ax$, and let $X = X_1 \oplus X_2$ be a direct sum of closed subspaces with projections $\pi_1, \pi_2$. For a real space the spectrum $\mathrm{Spec}$ of an operator means the spectrum of its complexification. For sets $\Lambda \subseteq \mathbb{C}$ and $i \ge 1$ write $\Lambda^i = \{\lambda_1 \cdots \lambda_i : \lambda_1, \dots, \lambda_i \in \Lambda\}$ (repetitions allowed), and $\Lambda \Sigma = \{\lambda \sigma : \lambda \in \Lambda, \sigma \in \Sigma\}$. A polynomial $X_1 \to X_1$ of degree at most $L$ is a finite sum of restrictions to the diagonal of multilinear maps $X_1^i \to X_1$ with $1 \le i \le L$.

Assume:

- (0) $F$ is a local diffeomorphism; in particular $A$ is invertible;
- (1) $A X_1 \subseteq X_1$, so that with $A_1 = \pi_1 A|_{X_1}$, $A_2 = \pi_2 A|_{X_2}$ and $B = \pi_1 A|_{X_2}$ the operator $A$ is block upper triangular with diagonal blocks $A_1, A_2$ and off-diagonal block $B$;
- (2) $\mathrm{Spec}(A_1) \subseteq \{z \in \mathbb{C} : |z| < 1\}$;
- (3) $0 \notin \mathrm{Spec}(A_2)$.

Let $L \ge 1$ be an integer with

$$\mathrm{Spec}(A_1)^{L+1}\, \mathrm{Spec}(A^{-1}) \subseteq \{z \in \mathbb{C} : |z| < 1\},$$

and assume moreover:

- (4) $\mathrm{Spec}(A_1)^i \cap \mathrm{Spec}(A_2) = \emptyset$ for every integer $i$ with $2 \le i \le L$ (no condition when $L = 1$);
- (5) $L + 1 \le r$.

Then:

1. There are a polynomial $R : X_1 \to X_1$ of degree at most $L$ with $R(0) = 0$ and $DR(0) = A_1$, an open neighbourhood $U_1$ of $0$ in $X_1$ and a $C^r$ map $K : U_1 \to X$ with $K(0) = 0$, $\pi_1 DK(0) = \mathrm{Id}$ and $\pi_2 DK(0) = 0$, such that $F \circ K = K \circ R$ on $U_1$. In particular $K(U_1)$ is a $C^r$ manifold invariant under $F$ and tangent to $X_1$ at $0$.
2. If, for some integer $M \ge 2$, $\mathrm{Spec}(A_1)^i \cap \mathrm{Spec}(A_1) = \emptyset$ for every integer $i$ with $M \le i \le L$, then $R$ in part 1 can be chosen of degree at most $M - 1$; for $M = 2$ it can be chosen linear, $R = A_1$.
3. The manifold of part 1 is unique among $C^{L+1}$ locally invariant manifolds tangent to $X_1$ at $0$: any two such manifolds coincide in a neighbourhood of $0$ in $X$. The maps $K$ and $R$ themselves need not be unique.

The subspace $X_1$ need not be a spectral subspace of $A$, and the complement $X_2$ need not be invariant under $A$.

## Depends on

None.

## Proof depends on

- [Spectral radius formula in a complex Banach algebra](../../../Analysis/operator-algebras/spectral-radius-formula.md): in the algebra of bounded operators on (the complexification of) $X$; Appendix A.1 of the source (pp. 321–322) uses $\rho(A) = \lim_i \|A^i\|^{1/i}$ to build equivalent norms with $\|A\| \le \rho(A) + \varepsilon$ and $\|A^{-1}\| \le \rho(A^{-1}) + \varepsilon$, in which the contraction estimates of Section 3 hold.
- [Banach's fixed-point theorem: existence](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md): the correction $K^{>}$ is the fixed point of a contraction (Lemma 3.4).
- [Banach's fixed-point theorem: uniqueness](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Expansion

A good breakdown follows the source's proof in Section 3: (i) the formal step, Lemma 3.1 (§3.1, p. 298), which uses the non-resonance condition (4) to solve recursively for polynomials $K^{\le}$ and $R$ of degree at most $L$ with $F \circ K^{\le}(x) = K^{\le} \circ R(x) + o(|x|^L)$, $R$ satisfying part 2's normal form when its extra non-resonance holds; (ii) the reformulation (3.9) of the invariance equation as a fixed-point problem for a correction $K^{>}$ vanishing to order $L$ at $0$ (§3.2); (iii) invertibility of the linearized operator $H \mapsto AH - H \circ R$ on functions vanishing to order $L$, Lemma 3.3 (§3.3), where the condition on $\mathrm{Spec}(A_1)^{L+1}\mathrm{Spec}(A^{-1})$ is used; (iv) the contraction argument of Lemma 3.4 (§3.4), which gives $K^{>}$ of class $C^{r-1}$ for finite $r$; (v) the sharp $C^r$ regularity of Proposition 3.5 (§3.5); and (vi) the uniqueness statement of part 3. Each of (i), (iii) and (iv) is a separate statement about operators on spaces of multilinear maps or of functions vanishing to a given order at $0$.

## Sources

- X. Cabré, E. Fontich and R. de la Llave, *The parameterization method for invariant manifolds I: Manifolds associated to non-resonant subspaces*, Indiana Univ. Math. J. 52(2) (2003), 283–328, §1.1 (notation: complexification, $\Lambda^n$, polynomials, pp. 286–287), §1.2, Theorem 1.1 with condition (1.2), pp. 287–288, with the discussion after it on p. 289 and Remark 4, pp. 290–291, for the remark that $X_1$ need not be spectral and $X_2$ need not be invariant.
