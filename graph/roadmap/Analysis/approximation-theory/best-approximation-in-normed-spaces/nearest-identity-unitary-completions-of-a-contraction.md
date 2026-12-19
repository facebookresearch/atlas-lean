# Nearest-identity unitary completions of a contraction

Let $T$ be a contraction on a separable complex Hilbert space $H$, and let $K$ be a specified auxiliary Hilbert space, also separable and possibly zero. Seek a unitary on the orthogonal sum with prescribed upper-left block,

$$U=\begin{pmatrix}T&X\\Y&Z\end{pmatrix}:H\oplus K\longrightarrow H\oplus K,$$

minimizing $\|U-I\|_{\rm HS}^2$. Only the compression of $U$ itself is prescribed; there is no condition on compressions of higher powers. Set $S=(T^*T)^{1/2}$, $D=(I-S^2)^{1/2}$ and $\mathcal D=\overline{\operatorname{ran}D}$. A completion of finite cost exists **if and only if**

$$I-\operatorname{Re}T\text{ is trace class},\qquad \dim K\ge\dim\mathcal D,\qquad \operatorname{Re}T=(T+T^*)/2.$$

Under those conditions the minimum squared cost is

$$m^2=2\operatorname{tr}(I-\operatorname{Re}T)+2\operatorname{tr}(I-S).$$

There is a unitary extension $V$ on $H$ of the polar isometry of $T$, so $T=VS$. Choose any such $V$ and any isometry $W:\mathcal D\to K$, extended as zero on $\mathcal D^\perp$ when used as a block. **All** the minimizing completions, and only those, are

$$\begin{pmatrix}
 T & -VDW^*\\ WD & I_K-WW^*+WSW^*
\end{pmatrix}.$$

In particular the unused part of the auxiliary space is fixed pointwise, while zero singular directions of $T$ may leave genuine freedom. For any finite-cost competitor let $Z=J_Z|Z|$ be the polar decomposition of its auxiliary corner, with $J_Z$ zero on $\ker Z$. Its exact excess cost is

$$\|U-I\|_{\rm HS}^2-m^2=\|(J_Z-I_K)|Z|^{1/2}\|_{\rm HS}^2.$$

Thus a finite-cost completion minimizes exactly when its auxiliary corner is positive. Having $T-I$ Hilbert–Schmidt alone does not suffice, even with unlimited auxiliary dimension.

## Depends on

- [Squared Hilbert–Schmidt norm in a family](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-2.md): use the sum of the squared norms of the images of an orthonormal basis, on complex Hilbert spaces here. Adding the contributions from the two coordinate bases gives the block decomposition of the squared cost. The same definition applies to blocks between different spaces.
- [Trace-class operators on an arbitrary Hilbert space](../../operator-theory/spectral-theory/trace-class-operators.md): for a positive operator $A$, finiteness of its basis sum $\sum_e\langle e,Ae\rangle$ is the trace-class criterion. Indeed the sum is the squared Hilbert–Schmidt norm of the positive square root; if finite, the square root is compact with square-summable singular values, and squaring it gives summable nonnegative eigenvalues. We use individual positive traces and do not subtract two infinite traces of identities.

## Proof depends on

- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-ideal-and-cyclic-trace.md): write $D_*=(I-TT^*)^{1/2}$. Unitarity gives $Y^*Y=D^2$ and $XX^*=D_*^2$. If the cost is finite, $T-I$, $Y$ and $X$ are Hilbert–Schmidt. The positive identity

$$2(I-\operatorname{Re}T)=(I-T)^*(I-T)+D^2=(I-T)(I-T)^*+D_*^2$$

then makes $I-\operatorname{Re}T$ trace class. Further, $\|Yx\|=\|Dx\|$, so $Dx\mapsto Yx$ is well defined and extends by continuity to an isometry $\mathcal D\to K$. These are the two necessary conditions.

Conversely suppose the conditions hold. By taking basis sums in the same identity all four positive summands have finite trace, since they are bounded above by $2(I-\operatorname{Re}T)$. In particular $I-T,D,D_*$ are Hilbert–Schmidt. The traces of $D^2$ and $D_*^2$ agree: the squared matrix-entry sum giving $\|I-T\|_{\rm HS}^2$ is unchanged by adjunction. Also $0\le I-S\le I-S^2$ by scalar calculus on $[0,1]$, so $I-S$ is trace class and Hilbert–Schmidt.
- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/polar-decomposition-of-closed-operators.md): the polar isometry identifies $(\ker T)^\perp$ with $(\ker T^*)^\perp$ and carries $S^2$ there to $TT^*$. On those subspaces $D^2$ and $D_*^2$ consequently have identical traces. On the respective kernels both defects squared are the identity. Equality of their finite full traces now gives $\dim\ker T=\dim\ker T^*<\infty$. Match the two kernels by any unitary between them to extend the polar isometry to a unitary $V$ on $H$. Thus $S_*=|T^*|=VSV^*$ and $D_*=VDV^*$. In particular this completion problem does not require assuming separately that the polar part has index zero.

Choose $W$ using the dimension condition. The displayed candidate $U$ factors as $\operatorname{diag}(V,I_K)$ times a unitary: identify $W\mathcal D$ with $\mathcal D$ and use on $\mathcal D\oplus\mathcal D$ the block matrix with rows $(S,-D)$ and $(D,S)$. Its two-sided unitarity follows from $S^2+D^2=I$ and $SD=DS$. Use the identity on the remaining spaces $\mathcal D^\perp$ and $(W\mathcal D)^\perp$, noting $S=I$ on the former. This gives exactly the claimed blocks, a positive $Z$ and finite cost (the off-diagonals factor through $D$ and $Z-I_K=W(S-I)W^*$).
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): to prove optimality consider any finite-cost completion. Its cost splits into

$$\|I-T\|_{\rm HS}^2+\|X\|_{\rm HS}^2+\|Y\|_{\rm HS}^2+\|I_K-Z\|_{\rm HS}^2.$$

The middle two terms both equal $\operatorname{tr}D^2$, independently of the completion. The remaining constraint $I_K-Z^*Z=X^*X$ makes $I_K-Z^*Z$ positive trace class. Its nonzero eigenvalues with multiplicity agree with those of $XX^*=D_*^2$, hence of $D^2$: for a positive eigenvalue $a$, $X$ maps its $X^*X$-eigenspace bijectively to the $XX^*$-eigenspace with inverse $X^*/a$. These compact positive operators have orthonormal eigenbases after adjoining their kernels. In particular $|Z|=(I_K-X^*X)^{1/2}$ has an orthonormal eigenbasis, and

$$\|I_K-|Z|\|_{\rm HS}^2=\|I-S\|_{\rm HS}^2$$

because both sides sum $(1-\sqrt{1-a})^2$ over the same nonzero defect eigenvalues. The zero defect eigenspaces can have different dimensions but contribute nothing.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): take a unit eigenvector $e$ of $|Z|$ with eigenvalue $s\in[0,1]$. Its contribution to $\|I_K-Z\|_{\rm HS}^2$ minus $(1-s)^2$ is $2(s-\operatorname{Re}\langle e,Ze\rangle)\ge0$. If $s>0$ this is $s\|(J_Z-I_K)e\|^2$ by the isometry of the polar part on its initial space; if $s=0$ both expressions are zero. Summing yields the stated excess identity with baseline

$$\|I-T\|_{\rm HS}^2+2\operatorname{tr}D^2+\|I-S\|_{\rm HS}^2.$$

The first defect trace combined with $\|I-T\|_{\rm HS}^2$ gives $2\operatorname{tr}(I-\operatorname{Re}T)$ by the positive identity above; the other combines with $\|I-S\|_{\rm HS}^2$ to give $2\operatorname{tr}(I-S)$ since $I-S^2+(I-S)^2=2(I-S)$. Thus the baseline equals $m^2$. Equality holds precisely when $Ze=se$ for every eigenbasis vector, equivalently $Z=|Z|$. The constructed unitary attains it.
- [Positive square roots are unique](../../operator-algebras/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md): it remains to show there are no further minimizers. With $Z\ge0$ write $Y=WD$ using the isometry already obtained from $Dx\mapsto Yx$. Then $Z^2=I_K-YY^*$, so uniqueness of the positive square root forces $Z=I_K-WW^*+WSW^*$. Now $X^*X=I_K-Z^2=YY^*$ has square root $WDW^*$. By the polar decomposition of $X$, including its possible zero block, $X=-J D W^*$ for an isometry $J$ from $\mathcal D$ onto $\mathcal D_*:=\overline{\operatorname{ran}D_*}$. Indeed its initial space as a polar map is $W\mathcal D$, and its final space is $\overline{\operatorname{ran}X}=\overline{\operatorname{ran}D_*}$ since $XX^*=D_*^2$ has kernel $\ker X^*$. The minus sign is absorbed into $J$.

The off-diagonal identity $T^*X+Y^*Z=0$ gives $T^*J=S$ on $\mathcal D$, first on the dense range of $D$ there, using $SD=DS$. Fix a unitary polar extension $V_0$ of $T$. For $x\in\mathcal D\cap(\ker S)^\perp$ this gives $S(V_0^*Jx-x)=0$. As $V_0^*J$ preserves the norm, the orthogonal difference in $\ker S$ must be zero. On $\ker S\subset\mathcal D$ the same identity makes $J$ an isometry into $\ker T^*$, hence onto by the finite dimension equality. Using this map on $\ker S$ and the original polar isometry elsewhere yields a unitary $V$ that agrees with $J$ on $\mathcal D$. This is exactly the claimed family. When $D=0$ in the feasible case, $T$ is unitary and the unique minimizer is $T\oplus I_K$; if $D\ne0$, $W$ and $-W$ already give distinct minimizers. Finally $T=\operatorname{diag}(1-1/n)_{n\ge1}$ on $\ell^2$ is a contraction and $I-T$ is Hilbert–Schmidt, but $I-\operatorname{Re}T$ has divergent trace. Thus even an infinite auxiliary space cannot produce a finite-cost completion in that example.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.3, Theorem 4.10, printed p. 139, for polar decomposition and the initial and final spaces; §6.3, Lemma 6.11, printed p. 165, for the Hilbert–Schmidt basis criterion and norm formula. Showing that finiteness of a positive operator’s basis trace sum implies trace-class membership is posed as an exercise in Problem 6.9, printed p. 169. The one-step completion criterion, the sharp cost and excess identity, and the full equality classification are deductions here.
