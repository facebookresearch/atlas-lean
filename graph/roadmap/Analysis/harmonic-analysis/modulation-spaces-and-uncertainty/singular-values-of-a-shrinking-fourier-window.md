# Singular values of a shrinking Fourier window

Let $E,F\subset\mathbb R$ be bounded Lebesgue measurable sets of positive measure. For $\epsilon>0$, extend $f\in L^2(E;\mathbb C)$ by zero and observe its Fourier transform on $\epsilon F=\{\epsilon y:y\in F\}$. With ordinary length measure in both spaces, this defines the compact operator

$$
 (A_\epsilon f)(\xi)=\frac1{\sqrt{2\pi}}\int_E e^{-i\xi x}f(x)\,dx,\qquad \xi\in\epsilon F.
$$

For $S=E,F$ let $h_j(S)$ be the $L^2(S,dx)$ norm of the monic polynomial of degree $j$ orthogonal to the polynomials of smaller degree. In particular $h_0(S)=\sqrt{|S|}$. Number singular values in decreasing order **starting at one**. For each fixed $j\ge0$,

$$
 s_{j+1}(A_\epsilon)=\frac{h_j(E)h_j(F)}{\sqrt{2\pi}\,j!}\,\epsilon^{j+1/2}\bigl(1+O_{E,F,j}(\epsilon^2)\bigr)\qquad(\epsilon\downarrow0).
$$

No interval, symmetry or boundary regularity is required. For example, the largest singular value is asymptotic to $\sqrt{\epsilon|E||F|/(2\pi)}$, whereas the next is of order $\epsilon^{3/2}$. These are norm rather than squared-energy asymptotics, and the relative error is for fixed index, not uniformly down the spectrum.

## Depends on

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): use the unitary angular-frequency convention in the statement. The zero-extended datum belongs to $L^1\cap L^2$ since $\int_E|f|\le\sqrt{|E|}\|f\|_2$, so the displayed integral represents its Fourier transform.
- [Singular value expansion of a compact operator](../../operator-theory/compact-and-fredholm/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md): singular values are the square roots of the eigenvalues of $A_\epsilon^*A_\epsilon$, with multiplicity and zeros appended in the finite-rank case. We use complex Hilbert spaces with inner products linear in the second argument; the complex singular-system construction is given below.

## Proof depends on

- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): output dilation $g\mapsto\sqrt\epsilon\,g(\epsilon y)$ is unitary from $L^2(\epsilon F)$ onto $L^2(F)$. It takes $A_\epsilon$ to $\sqrt{\epsilon/(2\pi)}\,T_\epsilon$, where $T_\epsilon$ has kernel $e^{-i\epsilon xy}$ on $F\times E$. This kernel is square integrable, hence gives a compact operator. Put $R_S=\max(1,\operatorname*{ess\,sup}_{x\in S}|x|)$ and $L=R_E R_F$. Write $u\otimes v^*$ for the map $f\mapsto u\langle v,f\rangle$. The exponential series gives $T_\epsilon=\sum_{n\ge0}(-i\epsilon)^n y^n\otimes(x^n)^*/n!$ in Hilbert–Schmidt norm: each rank-one norm in that class is the product of its vector norms, at most $\sqrt{|E||F|}\,L^n$ before its scalar coefficient. Absolute uniform convergence of the kernel series also identifies its sum.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): for $k\ge1$, realize the $k$th Hilbert exterior power of $L^2(S)$ as the alternating subspace of $L^2(S^k)$, with

$$
 (f_1\wedge\cdots\wedge f_k)(x_1,\ldots,x_k)=(k!)^{-1/2}\det[f_j(x_i)]_{i,j=1}^k.
$$

Expanding the two determinants in an inner product and integrating the products coordinate by coordinate gives $\langle f_1\wedge\cdots\wedge f_k,g_1\wedge\cdots\wedge g_k\rangle=\det[\langle f_i,g_j\rangle]$. Indeed each relative permutation occurs $k!$ times, cancelling the normalization; the one-variable products are integrable by Cauchy–Schwarz. The increasing-index wedges from any orthonormal basis form an orthonormal basis of this alternating space: products of the basis vectors span densely in $L^2(S^k)$, by iterating one-variable completeness and Fubini, and their signed permutation averages span densely in the alternating projection. Repeats vanish and reordering changes only the sign.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): for a compact map $T$, diagonalize the positive compact operator $T^*T$. For each orthonormal positive-eigenvalue vector $v_i$ write $T^*Tv_i=s_i^2v_i$, $u_i=Tv_i/s_i$. The $u_i$ are orthonormal and $T$ kills the remaining kernel vectors. The exterior map $\bigwedge^k T$ takes $f_1\wedge\cdots\wedge f_k$ to $Tf_1\wedge\cdots\wedge Tf_k$. On increasing wedges of the input singular basis its images are orthogonal output wedges times $s_{i_1}\cdots s_{i_k}$, or zero. This yields the bounded extension and the identity $\|\bigwedge^k T\|=\prod_{i=1}^k s_i(T)$: the largest product is realized by the first $k$ singular vectors when the rank is at least $k$; otherwise the map vanishes. Its action on arbitrary simple wedges follows from multilinearity and continuity, by approximating each vector with its basis expansion.
- [Gram–Schmidt diagonal identity](../../../LinearAlgebra/matrix-decompositions/inner-gram-schmidt-eq-norm-sq.md): orthogonalizing successive monomials without rescaling gives exactly the monic orthogonal polynomials on $S$. These have positive norms: a nonzero polynomial cannot vanish on a positive-measure set. Subtracting linear combinations of earlier vectors leaves a wedge unchanged; for orthogonal vectors the Gram determinant is the product of squared norms. Consequently $\|1\wedge x\wedge\cdots\wedge x^{k-1}\|=\prod_{i=0}^{k-1}h_i(S)$. The same orthogonalization for any distinct degrees shows that a wedge norm is at most the product of its original vector norms, since orthogonal projection only decreases the residual norm.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for a strictly increasing tuple $J=(n_1,\ldots,n_k)$ write $|J|=\sum n_i$, $J!=\prod n_i!$, and $W_J^S=x^{n_1}\wedge\cdots\wedge x^{n_k}$ on $S^k$. Multilinearity gives the operator series

$$
 \bigwedge^k T_\epsilon=\sum_J \frac{(-i\epsilon)^{|J|}}{J!}\,W_J^F\otimes(W_J^E)^*.
$$

For a finite kernel sum apply the exterior map to a simple wedge. Terms with repeated degrees vanish; collecting the permutations of any $J$ gives the determinant of pairings with the input vectors, exactly the pairing with $W_J^E$. For the infinite sum, the sum of the Hilbert–Schmidt norms of these terms **without** the powers of $\epsilon$, using the wedge bound just proved, is at most $C_k=(\sqrt{|E||F|}\,e^L)^k$: drop the index ordering and sum the $k$ exponential series. Therefore for $0<\epsilon\le1$ the partial sums converge in Hilbert–Schmidt norm. On each simple wedge their limit agrees with wedging the limits of the $k$ individual images, since $T_\epsilon$ is the operator-norm limit of the truncated exponential sums. The simple wedges span densely, so the asserted series is the exterior map.

The minimum total degree is $d_k=k(k-1)/2$, attained only by $(0,1,\ldots,k-1)$; to increase the total by just one, only the last entry can be increased. Factoring $(-i\epsilon)^{d_k}$ leaves $R-i\epsilon S+D_\epsilon$, where $R,S$ are the respective rank-one terms with their real factorial coefficients; both have real vectors. Every other total is at least $d_k+2$, hence $\|D_\epsilon\|_{\rm HS}\le C_k\epsilon^2$ and $\|S\|_{\rm HS}\le C_k$. Put $a_0=1$ and $a_k=\prod_{i=0}^{k-1}\frac{h_i(E)h_i(F)}{i!}$. Then $\|R\|=\|R\|_{\rm HS}=a_k>0$ by the Gram formula. The Hilbert–Schmidt inner product of $R$ and $S$ is real, so $\|R-i\epsilon S\|_{\rm HS}^2=a_k^2+\epsilon^2\|S\|_{\rm HS}^2$. For the lower bound, pair the operator with the normalized leading real input and output wedges. The matrix coefficient of $R$ is $a_k$ and that of $S$ is real, so the modulus before adding the remainder is at least $a_k$. The remainder changes that coefficient by at most $C_k\epsilon^2$. This proves, with no symmetry assumption on the windows,

$$
 a_k-C_k\epsilon^2\ \le\ \epsilon^{-d_k}\Big\|\bigwedge^k T_\epsilon\Big\|\ \le\ \sqrt{a_k^2+\epsilon^2 C_k^2}+C_k\epsilon^2.
$$

In particular the relative error in the product of the first $k$ singular values, compared with $a_k\epsilon^{d_k}$, is at most $b_k\epsilon^2$ with $b_k=C_k/a_k+C_k^2/(2a_k^2)$. Set $b_0=d_0=0$ for the empty product. Divide the product for $k=j+1$ by that for $k=j$. If $0<\epsilon\le1$ and $b_j\epsilon^2\le1/2$, the relative error of this quotient is at most $2(b_j+b_{j+1})\epsilon^2$, by subtracting one from the quotient of the two relative factors. Now $d_{j+1}-d_j=j$ and $a_{j+1}/a_j=h_j(E)h_j(F)/j!$. Reinstating the output factor $\sqrt{\epsilon/(2\pi)}$ proves the claim and its dependence on the set sizes, essential radii and polynomial norms through degree $j$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, (7.3), printed p. 187, for the angular-frequency Fourier convention, and Theorem 7.5 and Lemma 7.6, printed p. 190, for the unitary extension and its agreement with the integral on $L^1\cap L^2$. Theorem 6.7, (6.7), printed p. 161, gives the compact singular expansion. The exterior-power norm and expansion, shrinking-window constants, and relative error estimate are deductions here.
