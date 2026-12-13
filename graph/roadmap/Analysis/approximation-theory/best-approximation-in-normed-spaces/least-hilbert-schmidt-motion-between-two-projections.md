# Least Hilbert–Schmidt motion between two projections

Let $P,Q$ be orthogonal projections on a separable complex Hilbert space $H$, with $P-Q$ Hilbert–Schmidt. Among unitaries $U$ carrying the first projection to the second, $UPU^*=Q$, measure the motion by $\|U-I\|_2$, the Hilbert–Schmidt distance to the identity. Put

$$
 D_+=PH\cap\ker Q,\qquad D_-=QH\cap\ker P,\qquad
 X=QP+(I-Q)(I-P),\qquad C=|X|=\sqrt{I-(P-Q)^2}.
$$

Let $W$ be the polar partial isometry of $X$, zero on $\ker X$. **A finite-cost implementing unitary exists if and only if $\dim D_+=\dim D_-$.** Both dimensions are finite. When they agree, the minimum squared cost is

$$
 d_2^2=2\operatorname{tr}(I-C),\qquad
 \|P-Q\|_2^2\le d_2^2\le 2\|P-Q\|_2^2.
$$

Every finite-cost implementer satisfies the exact excess-cost identity

$$
 \|U-I\|_2^2-d_2^2=\|(U-W)C^{1/2}\|_2^2.
$$

Every minimizer equals $W$ on $(D_+\oplus D_-)^\perp$. On $D_+\oplus D_-$ it is determined by two independent arbitrary unitaries $D_+\to D_-$ and $D_-\to D_+$. In particular the minimizer is unique exactly when both defect spaces vanish. If the dimensions differ, the obstruction concerns **finite cost**: other implementing unitaries may still exist.

## Depends on

- [Squared Hilbert–Schmidt norm in a family](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-2.md): we use the squared family sum $\sum_j\|Te_j\|^2$ in an orthonormal basis. In the complex Hilbert space here Lemma 6.11 identifies this basis-independent sum with $\|T\|_2^2$ when finite. Finiteness also makes $T$ compact: truncating its input to the first finitely many basis vectors has operator-norm error bounded by the square root of the omitted sum, by Cauchy–Schwarz.
- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/polar-decomposition-of-closed-operators.md): use $X=WC$, with the polar factor initially isometric on $(\ker X)^\perp$ and final space $(\ker X^*)^\perp$. The arbitrary maps on the defects in the conclusion are extensions of this fixed isometry, not choices in the definition of $W$.

## Proof depends on

- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): write $P^\perp=I-P$, $Q^\perp=I-Q$ and $S=(P-Q)^2$. Since $XP=QX$, multiplication gives

$$
 X^*X=PQP+P^\perp Q^\perp P^\perp=I-S
 =QPQ+Q^\perp P^\perp Q^\perp=XX^*.
$$

Thus $0\le S\le I$, it commutes with both projections, and $\ker X=\ker X^*$. The orthogonal images in $Xz=QPz+Q^\perp P^\perp z$ show that $Xz=0$ exactly when $Pz\in D_+$ and $P^\perp z\in D_-$. Write $D=D_+\oplus D_-$. This is the eigenvalue-one subspace of the compact $S$, hence finite-dimensional. Diagonalize $S$ in an orthonormal basis, including its kernel, splitting every eigenspace into its $P$ and $P^\perp$ parts. In this basis $C$ has eigenvalues $c=\sqrt{1-s}$ for the corresponding eigenvalues $s$ of $S$. On each basis vector $e$ with $c>0$, $We=Xe/c$. Thus $W$ maps the $P$ part of $D^\perp$ into $QH$ and the $P^\perp$ part into $Q^\perp H$; its restriction to $D^\perp$ is onto $D^\perp$ by the polar decomposition. In particular $WP=QW$ on $D^\perp$.
- [Trace-class operators on an arbitrary Hilbert space](../../operator-theory/spectral-theory/trace-class-operators.md): the eigenvalues of $S$ sum to $\|P-Q\|_2^2$ since $\langle e,Se\rangle=\|(P-Q)e\|^2$. For $0\le s\le1$,

$$
 s/2\le1-\sqrt{1-s}=\frac{s}{1+\sqrt{1-s}}\le s.
$$

It follows by summing that $I-C$ is positive trace class and that twice its trace obeys the two stated cost bounds. If the defect dimensions agree, extend $W$ to $U_0$ by any two unitaries between the opposite defects. Its initial and final orthogonal decompositions show it is unitary and $U_0P=QU_0$. It satisfies $U_0 C=X$ even on $D$. Hence $U_0-I=U_0(I-C)+(X-I)$ is Hilbert–Schmidt: the first summand has squared column norms summing to $\sum(1-c)^2\le\sum(1-c)$ and $X-I=(Q-P)(2P-I)$ is Hilbert–Schmidt by unitarity of $2P-I$.
- [Finite-rank perturbation preserves the Fredholm index](../../operator-theory/compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-add-has-finite-range.md): for necessity take any implementing unitary $U$ with $U-I$ Hilbert–Schmidt. Its restriction sends $PH$ unitarily onto $QH$. The operator $A=Q|_{PH}:PH\to QH$ has kernel $D_+$, and its range has orthogonal complement $D_-$ in $QH$: for $y\in QH$, being orthogonal to $Q(PH)$ means being orthogonal to $PH$. On $PH$ the operator $U^* A$ differs from the identity by a compact operator $K$. Indeed on this space the difference is $U^*(Q-P)+(U^*-I)$, and $Q-P$ and $U-I$ are compact, as is the adjoint of a compact operator.

To see why the index of $I+K$ is zero, approximate $K$ in operator norm by a finite-rank $F$ with $\|K-F\|<1$ (project its relatively compact unit-ball image onto the span of a finite net). Then $I+K-F$ is invertible by the geometric series. Adding back $F$ preserves Fredholmness and index: explicitly, factor $I+K=(I+K-F)(I+G)$ with $G=(I+K-F)^{-1}F$ finite rank. Relative to $\operatorname{ran}G$ and its orthogonal complement, $I+G$ has upper triangular blocks with the identity lower diagonal block. Left multiplication by an invertible upper triangular block matrix subtracts the upper off-diagonal block times the second row from the first. The remaining finite square diagonal block has equal nullity and cokernel dimension and closed range, as does the resulting direct sum with the identity. Thus $U^* A$, and hence $A$, has closed range and equal nullity and cokernel dimension. This forces $\dim D_+=\dim D_-$.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for the minimum, fix an implementer $U$ and use the basis above. If $e\in PH$, then $Ue\in QH$ and $Xe=Qe$, so $\langle Ue,e\rangle=\langle Ue,Xe\rangle$. If $e\in P^\perp H$, the same follows with $Q^\perp$ in place of $Q$. For $c>0$ the last term is $c\langle Ue,We\rangle$. These two unit vectors have real inner product part at most one. In fact the squared-distance identity gives exactly

$$
 \|(U-I)e\|^2=2(1-c)+c\|(U-W)e\|^2.
$$

For $c=0$ the inner product with $e$ vanishes because $Xe=0$, so the same identity holds with zero final term. Summing nonnegative terms proves the excess-cost formula for every finite-cost implementer. The extensions $U_0$ constructed above have zero excess, and equality forces $Ue=We$ on every positive-$c$ basis vector. Continuity gives agreement on all of $D^\perp$. Unitarity then forces $U$ to carry $D$ onto itself, and the intertwining condition matches the two opposite defects as claimed. For positive equal defect dimension the two extensions can be varied, even just by a scalar phase on one of them.

Both comparison factors are sharp: in $\mathbb C^2$ take the two complex lines spanned by $(1,0)$ and $(\cos\theta,\sin\theta)$ with $0<\theta\le\pi/2$. Then $(P-Q)^2=\sin^2\theta\,I$ there by the two projection matrices. Thus $d_2^2/\|P-Q\|_2^2=2/(1+\cos\theta)$, tending to one as $\theta\downarrow0$ and attaining two at $\pi/2$. For an obstruction example take $\ell^2(\mathbb Z)$, with $P,Q$ projecting respectively onto the coordinates indexed by $n\ge0$ and $n\ge1$. The bilateral shift carries $P$ to $Q$ but the defect dimensions are one and zero; no finite-cost implementer exists.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.3, Theorem 4.10, printed p. 139, for polar decomposition and its initial and final spaces; §6.3, Lemma 6.11, printed p. 165, for the Hilbert–Schmidt basis criterion and norm. Invertibility of the identity plus a strict contraction is posed as an exercise in the first bullet of Problem 2.18, printed p. 88; here the geometric series for $F-K$ inverts $I+K-F$. The finite-cost existence criterion, the optimal cost and excess-cost identity, and the classification of all minimizers are deductions here.
