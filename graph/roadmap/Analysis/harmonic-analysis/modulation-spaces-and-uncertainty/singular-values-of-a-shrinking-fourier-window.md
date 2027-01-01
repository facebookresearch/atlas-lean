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

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): the unitary angular-frequency convention of the statement.
- [Singular value expansion of a compact operator](../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md): singular values are the square roots of the eigenvalues of $A_\epsilon^*A_\epsilon$, counted with multiplicity, with zeros appended when the rank is finite.

## Proof depends on

- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): compactness of the kernel operators and their Hilbert–Schmidt norms.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): integrals over products of the windows.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): singular systems of compact operators.
- [Gram–Schmidt diagonal identity](../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/inner-gram-schmidt-eq-norm-sq.md): the monic orthogonal polynomials and their norms.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): integrability of the zero-extended input, and norm bounds for pairings with monomials.

## Expansion

A good expansion links:

- a page defining the monic orthogonal polynomials of a bounded set of positive measure and their norms $h_j(S)$, with their existence and uniqueness (no page yet);
- the characterisation of singular values of a compact operator as approximation numbers, $s_n(T)=\min\{\|T-G\|:\operatorname{rank}G\le n-1\}$, and the resulting bound $|s_n(T)-s_n(T')|\le\|T-T'\|$ (no page yet);
- the norm of the $k$-th compound of a square matrix as the product of its $k$ largest singular values (no page yet);
- [Compound mul](../../../LinearAlgebra/determinants-and-matrix-identities/compound/compound-mul.md) (the Cauchy–Binet identity for compounds);
- [Det le prod diag](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/det-le-prod-diag.md) (Hadamard's inequality);
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md);
- [Gram–Schmidt diagonal identity](../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/inner-gram-schmidt-eq-norm-sq.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, (7.3), printed p. 187, for the angular-frequency Fourier convention, and Theorem 7.5 and Lemma 7.6, printed p. 190, for the unitary extension and its agreement with the integral on $L^1\cap L^2$. Theorem 6.7, (6.7), printed p. 161, gives the compact singular expansion. The main result is derived here.
