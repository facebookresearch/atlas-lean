# Block polar coordinates for the indefinite orthogonal group

Let $p,q\geq 1$, put $J=\operatorname{diag}(-I_p,I_q)$, and give $O(p,q)=\{g:g^{\mathsf T}Jg=J\}$ its embedded real matrix-group structure. Write $g=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)$, with $A$ of size $p\times p$. **The lower-left block $C$ is a free coordinate**: it can be any real $q\times p$ matrix. Together with the orthogonal polar factors $U$ of $A$ and $V$ of $D$, it determines $g$ uniquely. More precisely, put

$$S=(I_p+C^{\mathsf T}C)^{1/2},\qquad T=(I_q+CC^{\mathsf T})^{1/2},$$

using positive-definite square roots. The map

$$O(p)\times\mathbb R^{q\times p}\times O(q)\longrightarrow O(p,q),\qquad
(U,C,V)\longmapsto\begin{pmatrix}US&UC^{\mathsf T}V\\ C&TV\end{pmatrix}$$

is a diffeomorphism of manifolds, not an assertion about a direct product of groups. The four components are distinguished by $(\operatorname{sgn}\det A,\operatorname{sgn}\det D)$. Exactly two of them have determinant $+1$; only the $(+,+)$ component contains the identity.

## Proof

First complete a rectangular matrix to a square one. In singular-value bases for $C$, the identity $SC^{\mathsf T}=C^{\mathsf T}T$ amounts to $\sqrt{1+s^2}\,s=s\sqrt{1+s^2}$ for each singular value $s$. Define

$$H(C)=\begin{pmatrix}S&C^{\mathsf T}\\ C&T\end{pmatrix}.$$

Multiplying out $H(C)^{\mathsf T}JH(C)$ now gives $J$: the diagonal equations are $S^2-C^{\mathsf T}C=I_p$ and $T^2-CC^{\mathsf T}=I_q$, and the off-diagonal blocks vanish. In the same bases, $H(C)$ has blocks with diagonal entries $\sqrt{1+s^2}$ and off-diagonal entries $s$, and identity on unpaired directions. Their eigenvalues $\sqrt{1+s^2}\pm s$ are positive and multiply to one. Thus $H(C)$ is positive definite with determinant one. Multiplying it on the left by $\operatorname{diag}(U,I_q)$ and on the right by $\operatorname{diag}(I_p,V)$ gives the displayed matrix, still in $O(p,q)$.

Conversely, $g^{\mathsf T}Jg=J$ implies $g^{-1}=Jg^{\mathsf T}J$, so also $gJg^{\mathsf T}=J$. Reading the diagonal and off-diagonal block equations from the appropriate sides gives

$$A^{\mathsf T}A=I_p+C^{\mathsf T}C,\qquad DD^{\mathsf T}=I_q+CC^{\mathsf T},\qquad A^{\mathsf T}B=C^{\mathsf T}D.$$

In particular $A,D$ are invertible. Their polar decompositions, on the right for $A$ and the left for $D$, give $U=AS^{-1}$ and $V=T^{-1}D$. The last block equation becomes $S U^{\mathsf T}B=C^{\mathsf T}TV=SC^{\mathsf T}V$, forcing $B=UC^{\mathsf T}V$. This gives the inverse in the actual entries of $g$; no logarithm or choice of singular vectors enters it.

Both maps are smooth, including where singular values coincide. Indeed, on the open cone of positive-definite symmetric matrices the derivative of $P\mapsto P^2$ sends $Y$ to $PY+YP$. In orthonormal eigen-coordinates of $P$ it multiplies $Y_{ij}$ by $\lambda_i+\lambda_j>0$, so it is invertible on symmetric matrices. The inverse function theorem and the uniqueness of the positive root give a smooth square root there. All remaining operations in the two formulas are smooth. The groups here have their embedded structures, so these restrictions of smooth matrix formulas are smooth into the indicated groups.

Shrinking $C$ to $(1-t)C$ in these coordinates retracts the group onto $\operatorname{diag}(O(p),O(q))$, fixing that subgroup throughout. In $O(k)$ each determinant fibre is path connected: a determinant-one element has real orthogonal normal form in rotation blocks and fixed directions (pair any $-1$ eigenlines), so shrink each angle to zero; multiplication by a fixed reflection gives the other fibre. This includes $k=1$, where the fibres are points. Since $S,T$ have positive determinant, the two signs are precisely $\det U,\det V$; they cannot change along a path, and all four choices occur. Block-diagonal representatives multiply their signs coordinatewise, so the component group is $(\mathbb Z/2)^2$.

For example, take $p=q=2$, $C=\operatorname{diag}(3/4,0)$ and $U=V=\operatorname{diag}(-1,1)$. The result is

$$\begin{pmatrix}-5/4&0&3/4&0\\0&1&0&0\\3/4&0&-5/4&0\\0&0&0&1\end{pmatrix}.$$

It has determinant $+1$ but both diagonal blocks have negative determinant. It cannot be joined to the identity even inside $O(2,2)$.

## Depends on

- [Polar decomposition of invertible real matrices](polar-decomposition-gl-real.md): the orthogonal factor of each diagonal block (apply the right-factor convention to the transpose for a positive factor on the left).

## Proof depends on

- [Real singular value decomposition](../../singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md): the two square roots on paired singular directions.
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md): smoothness of the positive square root without differentiating eigenvectors.

## Sources

- F. Paulin, [*Introduction aux groupes de Lie pour la physique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_centrale.pdf#page=18), 2023–24, §1.1, Proposition 1.5, pp. 18–19 (embedded groups), Theorem 1.8 and Corollary 1.9, pp. 20–23 (polar factors and component table; the restriction to indefinite groups is referred to Mneimné–Testard). Exercise E.1(4), p. 13, and its indication on p. 50 give smoothness of the positive square root via the logarithm.
- A. A. Ungar, “Parametric Realization of the Lorentz Transformation Group in Pseudo-Euclidean Spaces”, *Journal of Geometry and Symmetry in Physics* **38** (2015), 39–108; [author version, Definition 7, Theorem 8, formula (81), p. 13](https://arxiv.org/pdf/1505.02301v1#page=13), and Lemma 1, formulas (53)–(54), p. 8. Ungar requires both determinant one and positive leading block determinant: this is the identity component in Paulin’s notation. Allowing both orthogonal factors to take either sign gives the full-group formula above.
- [Tau Ceti, *Lie groups, part II*, §7.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/LieGroupsPartII/README.md#L641-L659), the self-adjoint linear model: the check for $O(p,q)$ uses the compact factor and a symmetric logarithm. Here the coordinate instead is the lower-left block of the group element itself.
