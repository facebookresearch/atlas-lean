# Nearest-identity unitary completions of a contraction

Let $T$ be a contraction on a separable complex Hilbert space $H$, and let $K$ be a specified auxiliary Hilbert space, also separable and possibly zero. Seek a unitary on the orthogonal sum with prescribed upper-left block,

$$U=\begin{pmatrix}T&X\\Y&Z\end{pmatrix}:H\oplus K\longrightarrow H\oplus K,$$

minimizing $\|U-I\|_{\rm HS}^2$. Here $\|A\|_{\rm HS}^2=\sum_e\|Ae\|^2$ over an orthonormal basis $(e)$ of the domain of $A$, also when $A$ maps between different spaces, and a positive operator $A$ is trace class when $\operatorname{tr}A=\sum_e\langle e,Ae\rangle$ is finite. Only the compression of $U$ itself is prescribed; there is no condition on compressions of higher powers. Set $S=(T^*T)^{1/2}$, $D=(I-S^2)^{1/2}$ and $\mathcal D=\overline{\operatorname{ran}D}$. A completion of finite cost exists **if and only if**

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

- [Squared Hilbert–Schmidt norm in a family](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-2.md)
- [Trace-class operators on an arbitrary Hilbert space](../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Positive elements are the squares of positive elements](../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)

## Proof depends on

- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Positive square roots are unique](../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Expansion

A good expansion links:

- The Hilbert dimension of a Hilbert space (the common cardinality of its orthonormal bases), used in $\dim K\ge\dim\mathcal D$.
- Basis independence of the Hilbert–Schmidt norm between two Hilbert spaces, with $\|A\|_{\rm HS}=\|A^*\|_{\rm HS}$ (Teschl, §6.3, Lemma 6.11, printed p. 165).
- Hilbert–Schmidt operators between separable Hilbert spaces are compact.
- Positive square roots commute with unitary conjugation: $(VAV^*)^{1/2}=VA^{1/2}V^*$ for $A\ge0$ and $V$ unitary.
- Unitary extensions of the partial isometry in a polar decomposition $T=V_0|T|$: they exist exactly when $\dim\ker T=\dim\ker T^*$, and are $V_0+\Omega(I-P)$ with $\Omega:\ker T\to\ker T^*$ unitary and $P$ the projection onto $(\ker T)^\perp$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), for the conventions used here: the absolute value $|A|$, the polar decomposition and the initial and final spaces of its partial isometry, §4.3, Theorem 4.10, printed p. 139; the Hilbert–Schmidt norm as a basis sum, §6.3, Lemma 6.11, printed p. 165. The main result is derived here.
