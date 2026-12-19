# Realizing one compressed resolvent in a spectral interval

Let $H\ne0$ be a complex Hilbert space. We are given a single bounded operator $T=X+iY$, with $X=(T+T^*)/2$ and $Y=(T-T^*)/(2i)$. Fix a real center $c$ and radius $r\ge0$. Is there a Hilbert space $\mathcal K$, an isometry $V:H\to\mathcal K$, and a bounded self-adjoint $A$ on $\mathcal K$ such that

$$T=V^*(A-iI)^{-1}V,\qquad \sigma(A)\subset[c-r,c+r]?$$

The answer is **yes if and only if** both of the following operator inequalities hold on $H$:

$$W:=Y-T^*T\ \ge0,\qquad P(c):=I-Y-2cX+c^2Y\ \le r^2Y.$$

The real and imaginary parts need not commute. Equivalently, for $a=c-r$, $b=c+r$, the tests are positivity of $\left(\begin{smallmatrix}Y&X\\ X&I-Y\end{smallmatrix}\right)$ and $(1-ab)Y+(a+b)X-I\ge0$. These conditions concern **one resolvent at $i$**, not the compression of $A$ itself or a prescribed resolvent on a whole set of spectral parameters.

For every feasible interval the least possible dimension of the auxiliary space $\mathcal K\ominus VH$ is exactly

$$\dim\overline{\operatorname{ran} W^{1/2}}.$$

This is a Hilbert-space dimension; the formula does not subtract two infinite cardinals. In finite dimension the minimum ambient dimension is $\dim H+\operatorname{rank}W$, equivalently the rank of the displayed block. No auxiliary space is needed exactly when the interval tests hold and $W=0$.

A realization for **some bounded interval** exists exactly when $W\ge0$ and $Y\ge\epsilon I$ for some $\epsilon>0$. For such data the least spectral radius about any prescribed real $c$ (the minimum of $\|A-cI\|$ over realizations) is

$$r_*(c)=\big\|Y^{-1/2}P(c)Y^{-1/2}\big\|^{1/2}.$$

It is attained on a space of the minimum auxiliary dimension. There is exactly one optimal center $c_*$ for the shortest enclosing interval, and $r_*(c)^2\ge r_*(c_*)^2+(c-c_*)^2$. Uniqueness here is of the center, not of the realizing operator.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../hilbert-adjoint-operator.md): a compression uses an isometry, $V^*V=I_H$; it is not a similarity or a restriction to a reducing subspace. Positivity and inequalities are in quadratic-form order for self-adjoint bounded operators. We use $(A-iI)^{-1}$, whose imaginary part is nonnegative.

## Proof depends on

- [Ordered first resolvent identity](../../../not-yet-classified/riesz-integral/resolvent-mul-resolvent.md): for a realization write $R=(A-iI)^{-1}$, $J=RV$ and $K=AJ=V+iJ$. Since $A$ is self-adjoint, $R^*=(A+iI)^{-1}$. The first resolvent identity (with our sign convention) gives $R-R^*=2iR^*R$; the two resolvent factors commute with each other, not necessarily after compression. Consequently

$$V^*J=T,\qquad J^*J=Y,\qquad J^*K=K^*J=X,\qquad K^*K=I-Y.$$

For example $J^*K=T^*+iY=X$. In particular $W=J^*(I-VV^*)J\ge0$, a genuine defect inequality rather than an equality for a general compression. Spectral containment is equivalent to $\|A-cI\|\le r$. Apply this bound to $Jx$ to obtain $(K-cJ)^*(K-cJ)=P(c)\le r^2Y$. This establishes necessity without replacing $T^*T$ by $X^2+Y^2$.
- [Positive elements are the squares of positive elements](../../../operator-algebras/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md): conversely assume both tests. Take $\mathcal D=\overline{\operatorname{ran}W^{1/2}}$, $\mathcal K=H\oplus\mathcal D$, and define the three columns

$$Vx=(x,0),\qquad Jx=(Tx,W^{1/2}x),\qquad K=V+iJ.$$

Direct multiplication gives all four identities above. In particular $P(c)$ is automatically positive whenever $W\ge0$. For the equivalent first block test, the Gram matrix of $(J,K)$ is $\left(\begin{smallmatrix}Y&X\\X&I-Y\end{smallmatrix}\right)$. Algebraically, changing the columns to $(K-iJ,J)$ is an invertible scalar block change, transforming this Hermitian matrix by congruence to $\left(\begin{smallmatrix}I&T\\T^*&Y\end{smallmatrix}\right)$ whether or not it is positive. The latter quadratic form on $(u,v)$ is $\|u+Tv\|^2+\langle v,Wv\rangle$. This proves equivalence in both directions. Rearranging the second inequality yields the endpoint expression. If $r=0$, the centered inequality forces $K=cJ$, so $A=cI$ already satisfies $(A-iI)J=V$.
- [Douglas' lemma: majorization gives a norm-bounded factor](exists-factorization-of-majorization.md): when $r>0$ put $M=\overline{JH}\subset\mathcal K$. Prescribe on $JH$ the action $C(Jx)=(K-cJ)x/r$. The second inequality is exactly $\|C(Jx)\|\le\|Jx\|$, ensuring well-definedness even before knowing any lower bound on $Y$. This extends to a contraction $C:M\to\mathcal K$. It is symmetric as a column, meaning $\langle Cu,v\rangle=\langle u,Cv\rangle$ on $M$, by $J^*K=K^*J$. It remains to complete the column **without adding any more space**.

Decompose $\mathcal K=M\oplus M^\perp$ and write $C=(C_0,C_1)^\top$. Then $C_0=C_0^*$ and $C_1^*C_1\le I_M-C_0^2$. Put $D=(I_M-C_0^2)^{1/2}$. The bounded-factor step here is elementary: $Z(Du)=C_1u$ is well-defined and contractive, extends to $\overline{\operatorname{ran}D}$, and setting it to zero on the orthogonal complement gives $Z:M\to M^\perp$ with $C_1=ZD$. Since $C_0$ commutes with its defect $D$ by functional calculus, the self-adjoint block $L=\left(\begin{smallmatrix}C_0&D\\D&-C_0\end{smallmatrix}\right)$ on $M\oplus M$ squares to the identity. Thus $\widetilde C=\operatorname{diag}(I_M,Z)L\operatorname{diag}(I_M,Z)^*$ on $M\oplus M^\perp$ is a self-adjoint contraction, and its first column is exactly $C$. With $A=cI+r\widetilde C$ we now have $AJ=K$ and $\|A-cI\|\le r$. As also in the radius-zero case, $V=K-iJ=(A-iI)J$ gives $V^*(A-iI)^{-1}V=V^*J=T$. No commutation of $X,Y$ or inversion of a singular defect was used.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): in **any** realization the component $N=(I-VV^*)J$ in the auxiliary space has $N^*N=W$. Hence mapping $W^{1/2}x$ to $Nx$ is an isometry between the ranges in their induced norms, extending to their closures. This is the dimension lower bound, attained by the constructed $H\oplus\mathcal D$. In finite dimensions the rank of the moment block is $\dim H+\operatorname{rank}W$ by the same invertible column change and completion of the square. Extra auxiliary directions of any desired dimension may be appended with $A=cI$ there, leaving the data unchanged.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): if any bounded realization exists, then $Y=V^*(I+A^2)^{-1}V\ge(1+\|A\|^2)^{-1}I$ by spectral calculus. Conversely if $Y\ge\epsilon I$ and $W\ge0$, conjugating the second inequality by $Y^{-1/2}$ shows it holds precisely for $r^2\ge\|Y^{-1/2}P(c)Y^{-1/2}\|$, since $P(c)$ is positive. This quantity is finite and the criterion applies even at equality. In particular no smaller norm about that center is possible. Injectivity of $Y$ alone would be insufficient in infinite dimension: take $T=i\,\operatorname{diag}(1/n)_{n\ge1}$ on $\ell^2$. It passes the defect test, but $Y$ is not bounded below.

To optimize the center put $B=Y^{-1/2}XY^{-1/2}$, $D_0=Y^{-1/2}(I-Y)Y^{-1/2}$. Then

$$r_*(c)^2=c^2+\sup_{\|u\|=1}\big(\langle u,D_0u\rangle-2c\langle u,Bu\rangle\big).$$

The supremum of these affine functions is convex and $2\|B\|$-Lipschitz. The quadratic term makes the sum coercive and strictly convex, so a unique minimizer exists on the real line. For $0<t<1$ apply convexity of $r_*^2-c^2$ at $(1-t)c_*+tc$ and use minimality of $c_*$; rearrangement gives $r_*(c)^2-r_*(c_*)^2\ge(1-t)(c-c_*)^2$. Let $t\downarrow0$ for the stated estimate.

For a noncommuting example take $A=\operatorname{diag}(-1,0,2)$ and let $V$ have orthonormal columns $(1,1,0)^\top/\sqrt2$ and $(1,-1,2)^\top/\sqrt6$. The diagonal entries of $T$ are $-1/4+3i/4$ and $11/60+23i/60$, and both off-diagonal entries are $-(1+i)/(4\sqrt3)$. Thus $(XY-YX)_{12}=1/(5\sqrt3)\ne0$. The data are realized in $[-1,2]$ with one auxiliary direction, and zero directions are impossible: without an auxiliary space $T$ would be unitarily equivalent to a self-adjoint operator's resolvent, which is normal. Hence the minimum auxiliary dimension in this example is one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=97), §2.4, (2.84), printed p. 85, for the first resolvent identity; §3.1, (3.42)–(3.43), printed p. 107, for the scalar spectral integral of a resolvent and its imaginary part. The interval tests, symmetric-column construction, minimal auxiliary dimension and optimization over spectral radii and centers are deductions here.
