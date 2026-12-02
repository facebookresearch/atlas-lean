# An essential matrix determines four relative poses

From an essential matrix the relative rotation and the direction of translation of the second camera can be recovered, up to the sign of the translation and a choice between two rotations. This leaves four candidate camera pairs. A correspondence from a finite point off the baseline and in front of both cameras selects one of them.

**Theorem.** Let $E$ be a real $3 \times 3$ matrix with singular values $(1, 1, 0)$. Choose a singular value decomposition $E = U \operatorname{diag}(1, 1, 0) V^{\mathsf T}$ with $U, V \in SO(3)$, which is possible because the third singular value is $0$. Write $u_3$ for the third column of $U$, and let

$$W = \begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad Z = \begin{pmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$

1. *(Factorizations.)* The factorizations $E = \pm S R$ with $S$ skew-symmetric of Frobenius norm $\sqrt 2$ and $R \in SO(3)$ are exactly $S = \pm U Z U^{\mathsf T}$ with $R = U W V^{\mathsf T}$ or $R = U W^{\mathsf T} V^{\mathsf T}$. One of the two rotations gives $E = SR$ and the other gives $E = -SR$, for the same $S$.
2. *(Four cameras.)* With first camera $P = [I \mid 0]$, the second normalized camera $P'$ with essential matrix $E$, up to scale and with unit baseline, is one of

    $$[U W V^{\mathsf T} \mid u_3], \quad [U W V^{\mathsf T} \mid -u_3], \quad [U W^{\mathsf T} V^{\mathsf T} \mid u_3], \quad [U W^{\mathsf T} V^{\mathsf T} \mid -u_3].$$

3. *(Twisted pair.)* $U W^{\mathsf T} V^{\mathsf T} = (U W V^{\mathsf T})\, V \operatorname{diag}(-1, -1, 1) V^{\mathsf T}$. The factor $V \operatorname{diag}(-1, -1, 1) V^{\mathsf T}$ is the rotation through $180^\circ$ about the line joining the two camera centres, so the third and first solutions differ by this half-turn. The first two solutions differ in the direction of the translation.

For a finite space point off the baseline and in front of both cameras in the true configuration, the point reconstructed from its two images lies in front of both cameras in exactly one of the four solutions. Testing one such point therefore decides the pose. A point on the baseline images to the epipoles; that correspondence cannot identify a unique triangulated point.

## Depends on

- [Characterization of essential matrices by their singular values](essential-matrix-singular-value-characterization.md)

## Proof depends on

- [Characterization of essential matrices by their singular values](essential-matrix-singular-value-characterization.md)
- [Real singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Expansion

Proof outline: (1) S has the same left null space as E, spanned by u_3, so S = ±U Z U^T after the norm normalization. (2) Write R = U X V^T with X ∈ SO(3). Then Z X = ±diag(1,1,0), which forces X ∈ {W, W^T}. Verification that the rotation fails without U, V ∈ SO(3): det(U W V^T) = det U det V. (3) t spans the null space of S^T, so t = ±u_3 with ‖t‖ = 1. (4) Twisted pair: V W^T W^T V^T = V diag(−1,−1,1) V^T, and v_3 spans the null space of E, i.e. the first epipole direction. The in-front-of-both-cameras uniqueness is argued in the source from Figure 9.12; a written cheirality proof (depths of the triangulated point have opposite signs between twisted or translation-flipped pairs) is the missing substep.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685), ISBN 978-0-521-54051-3. [Chapter 9, ‘Epipolar Geometry and the Fundamental Matrix’ (authors’ copy)](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.6.2: Result 9.18 (two factorizations, 'ignoring signs') with its proof, pp. 258–259; the baseline normalization ‖t‖ = 1, t = u₃ and Result 9.19 (four solutions), p. 259; Section 9.6.3 (geometrical interpretation, twisted pair and the in-front-of-both-cameras test, Figure 9.12), pp. 259–260.
