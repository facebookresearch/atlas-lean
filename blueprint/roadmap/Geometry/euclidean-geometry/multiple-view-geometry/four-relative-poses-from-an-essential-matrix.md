# An essential matrix determines four relative poses

From an essential matrix the relative rotation and the direction of translation of the second camera can be recovered, up to the sign of the translation and a choice between two rotations. This leaves four candidate camera pairs. A correspondence from a finite point off the baseline and in front of both cameras selects one of them.

**Theorem.** Let $E$ be a real $3 \times 3$ matrix with singular values $(1, 1, 0)$. Choose a singular value decomposition $E = U \operatorname{diag}(1, 1, 0) V^{\mathsf T}$ with $U, V \in SO(3)$, which is possible because the third singular value is $0$. Write $u_3$ for the third column of $U$, and let

$$W = \begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad Z = \begin{pmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$

1. *(Factorizations.)* The factorizations $E = \pm S R$ with $S$ skew-symmetric of Frobenius norm $\sqrt 2$ and $R \in SO(3)$ are exactly $S = \pm U Z U^{\mathsf T}$ with $R = U W V^{\mathsf T}$ or $R = U W^{\mathsf T} V^{\mathsf T}$. One of the two rotations gives $E = SR$ and the other gives $E = -SR$, for the same $S$.
2. *(Four cameras.)* With first camera $P = [I \mid 0]$, the second normalized camera $P'$ with essential matrix $E$, up to scale and with unit baseline, is one of

    $$[U W V^{\mathsf T} \mid u_3], \quad [U W V^{\mathsf T} \mid -u_3], \quad [U W^{\mathsf T} V^{\mathsf T} \mid u_3], \quad [U W^{\mathsf T} V^{\mathsf T} \mid -u_3].$$

3. *(Twisted pair.)* $U W^{\mathsf T} V^{\mathsf T} = (U W V^{\mathsf T})\, V \operatorname{diag}(-1, -1, 1) V^{\mathsf T}$. The factor $V \operatorname{diag}(-1, -1, 1) V^{\mathsf T}$ is the rotation through $180^\circ$ about the line joining the two camera centres, so the third and first solutions differ by this half-turn. The first two solutions differ in the direction of the translation.

**Depth and the choice among the four solutions.** The *depth* of a finite point $X = (\tilde X, 1)$ with respect to a normalized camera $[R \mid t]$ is the third coordinate of $R\tilde X + t$, its coordinate along the camera's principal axis; $X$ is *in front of* the camera when this depth is positive. For a candidate pair $[I \mid 0]$, $[R \mid t]$ and image points $x = (x_1, x_2, 1)^{\mathsf T}$, $x' = (x'_1, x'_2, 1)^{\mathsf T}$, the *reconstructed point* is the common point of the two back-projected lines $\{\lambda x\}$ and $\{\tilde Y : R\tilde Y + t \in \mathbb R x'\}$. When these lines are parallel, the reconstructed point is at infinity, and it is in front of neither camera.

**Cheirality.** Let $(I, 0)$, $(R, t)$ be the true pose, with essential matrix a nonzero multiple of $E$, and let $X$ be a finite space point, not on the baseline, in front of both true cameras, with images $x$ and $x'$. Then exactly one of the four solutions of part 2 has a finite reconstructed point in front of both of its cameras, namely $[R \mid t/\|t\|]$, whose reconstructed point is $X/\|t\|$. Testing one such point therefore decides the pose.

**Example.** Let the true pair be $[I \mid 0]$, $[I \mid t]$ with $t = (-1, 0, 0)^{\mathsf T}$, so the second centre is $(1, 0, 0)^{\mathsf T}$ and $E = [t]_\times$. With $U = [-e_3, e_2, e_1]$ and $V = [e_2, e_3, e_1]$, both in $SO(3)$, one has $U W V^{\mathsf T} = I$, $U W^{\mathsf T} V^{\mathsf T} = \operatorname{diag}(1, -1, -1)$ and $u_3 = e_1$, so the true camera is $[U W V^{\mathsf T} \mid -u_3]$. The point $X = (1/2, 0, 1)^{\mathsf T}$ is off the baseline, at depth $1$ in both cameras, with images $x = (1/2, 0, 1)^{\mathsf T}$ and $x' = (-1/2, 0, 1)^{\mathsf T}$. The solution $[U W V^{\mathsf T} \mid u_3]$ reconstructs $(-1/2, 0, -1)^{\mathsf T}$, behind both cameras. Under $[U W^{\mathsf T} V^{\mathsf T} \mid \pm u_3]$ the point $\mu x$ maps to $(\mu/2 \pm 1, 0, -\mu)^{\mathsf T}$, never a multiple of $x'$, so for both of these solutions the two lines are parallel and the reconstructed point is at infinity.

A point on the baseline images to the epipoles; that correspondence cannot identify a unique reconstructed point.

## Depends on

- [Characterization of essential matrices by their singular values](essential-matrix-singular-value-characterization.md)

## Proof depends on

- [Characterization of essential matrices by their singular values](essential-matrix-singular-value-characterization.md)
- [Real singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)
- [Mul Vec cross mul Vec of mem orthogonal Group](../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md)

## Proof sketch

(1) S has the same left null space as E, spanned by u_3, so S = ±U Z U^T after the norm normalization; here U Z U^T = −[u_3]_× by rotation equivariance, [Qa]_× = Q[a]_× Q^T for Q ∈ SO(3). (2) Write R = U X V^T with X ∈ SO(3). Then Z X = ±diag(1,1,0), which forces X ∈ {W, W^T}; the rotations have determinant det U det V = 1. (3) t spans the null space of S^T, so t = ±u_3 with ‖t‖ = 1. (4) Twisted pair: V W^T W^T V^T = V diag(−1,−1,1) V^T, and v_3 spans the null space of E, the baseline direction seen from the first camera. (5) Cheirality. For a candidate [R_c | t_c], write the reconstructed point as λx with R_c λx + t_c = μx'; its depths are λ and μ. Reversing the translation, t_c ↦ −t_c, replaces (λ, μ) by (−λ, −μ). For the twisted partner [H R_c | t_c], with H the half-turn about t_c, note that R_c x, x' and t_c are coplanar because x'^T E x = 0, and decompose R_c x = α t_c + ρ n and x' = β t_c + γ n with n a unit vector of that plane orthogonal to t_c; ρ ≠ 0 and γ ≠ 0 because X is off the baseline. Since H R_c x = α t_c − ρ n, the components along n give λρ = μγ for the candidate and −λ'ρ = μ'γ for its partner. So at most one member of a twisted pair has depths of equal sign, and the partner's reconstructed point is at infinity exactly when α + ρβ/γ = 0, as in the example. Hence the two candidates with the true rotation give depths (+,+) and (−,−), and the other two give depths of opposite signs or a point at infinity. The true candidate reconstructs X/‖t‖, with positive depths.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685), ISBN 978-0-521-54051-3. [Chapter 9, ‘Epipolar Geometry and the Fundamental Matrix’ (authors’ copy)](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Example 9.6: the depth of a point as its distance from the camera centre measured along the principal axis, p. 249; Section 9.6.2: Result 9.18 (two factorizations, 'ignoring signs') with its proof, pp. 258–259; the baseline normalization ‖t‖ = 1, t = u₃ and Result 9.19 (four solutions), p. 259; Section 9.6.3 (geometrical interpretation, twisted pair and the in-front-of-both-cameras test, Figure 9.12), pp. 259–260.
