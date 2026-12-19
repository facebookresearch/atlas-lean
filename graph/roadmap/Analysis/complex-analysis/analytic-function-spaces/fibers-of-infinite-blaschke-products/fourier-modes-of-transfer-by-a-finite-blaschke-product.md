# Fourier modes of transfer by a finite Blaschke product

This result treats **finite Blaschke products**: let $B$ have degree $N\ge2$ and satisfy $B(0)=0$. Give the unit circle normalized arclength $dm=d\theta/(2\pi)$, write $b=B'(0)$ and let $d\ge1$ be the multiplicity of the zero at the origin. For an integrable density $f$ define its transfer by averaging over the preimages of a boundary point $w$:

$$
 (Tf)(w)=\sum_{B(\zeta)=w}\frac{f(\zeta)}{|B'(\zeta)|},\qquad |w|=1.
$$

There are $N$ distinct terms, their positive weights sum to one, and $T$ is the adjoint on $L^2(m)$ of the isometry $Uh=h\circ B$. For $m_0\ge1$ write $V_{m_0}=\operatorname{span}\{z,z^2,\ldots,z^{m_0}\}$ on the circle, excluding the constant. This space is invariant under $T$; if $[z^n]$ denotes the Taylor coefficient at zero, then

$$
 T(z^n)=\sum_{j=1}^n\overline{[z^n]B(z)^j}\,z^j.
$$

- If $b\ne0$, the restriction has simple eigenvalues $\bar b,\bar b^2,\ldots,\bar b^{m_0}$. For some finite $C(B,m_0)$ and all $k\ge0$, $|b|^k\le\|T^k|_{V_{m_0}}\|\le C(B,m_0)|b|^k$; the rate is sharp.
- If $b=0$, then $d\ge2$ and $\operatorname{rank}(T^k|_{V_{m_0}})=\lfloor m_0/d^k\rfloor$. Hence the least iterate killing *all* these modes is $\lfloor\log_d m_0\rfloor+1$.

On the full $L^2(m)$, $T^k f$ converges in norm for each fixed $f$ to its constant mean $\Pi f=\int f\,dm$. Yet $\|T^k-\Pi\|=1$ for every $k\ge1$. Thus neither the finite-dimensional decay constant nor finite extinction gives uniform convergence on the mean-zero unit ball.

## Depends on

- [Blaschke products](blaschke-product.md): here the product is finite, with a unimodular prefactor and all zeros in the open disk. With multiplicities it has ordinary factors $(z-a)/(1-\bar a z)$, including $z$ when $a=0$; constant phase factors may be absorbed into the prefactor. It is holomorphic on a neighborhood of the closed disk, with modulus one on the circle.

## Proof depends on

- [Blaschke factors](blaschke-factor.md): write $B(e^{it})=e^{i\beta(t)}$ for a lifted boundary argument. Logarithmic differentiation of an individual factor gives on $|z|=1$ the real positive angular derivative $(1-|a|^2)/|z-a|^2$; it is $1$ for a zero at the origin. Each factor winds once about the circle: the numerator $e^{it}-a$ encloses zero and the denominator $1-\bar a e^{it}$ does not. Consequently $\beta(t+2\pi)=\beta(t)+2\pi N$ and $\beta^\prime(t)=\sum_a(1-|a|^2)/|e^{it}-a|^2=|B^\prime(e^{it})|>0$. The last equality follows by differentiating $e^{i\beta(t)}$ directly. Thus every fiber on the circle has exactly $N$ simple points. Substitution in the $N$ inverse branches of the strictly increasing lift gives $\int (Tf)h\,dm=\int f(h\circ B)\,dm$ for integrable $f$ and bounded $h$. The formula is well-defined almost everywhere for representatives, because the boundary covering maps arclength-null sets to null sets. The inverse branches permute around the circle cut, so the sum for $T1$ is continuous.

For $l>0$ the mean of $B^l$ on the circle is $B(0)^l=0$ by its convergent Taylor expansion; conjugation gives the negative Fourier moments as well. Hence $T1$ has every nonconstant Fourier coefficient zero and mean one. By completeness of the Fourier system it equals one almost everywhere, and by continuity everywhere. This proves both the weight normalization and preservation of arclength under $B$. Substitution extends the adjoint identity to $L^2$ by density, since composition is now an isometry and the weighted Cauchy–Schwarz inequality gives $|Tf|^2\le T(|f|^2)$, with integral $\|f\|_2^2$ on the right.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): for $n>0$ and $j>0$, the $j$th Fourier coefficient of $T(z^n)$ is $\int z^n\overline{B(z)^j}\,dm=\overline{[z^n]B^j}$. Its zeroth coefficient is zero. For a negative index $-j$ it is the mean of $z^nB(z)^j$, also zero. The positive coefficients vanish for $j>n$, since $B$ has a zero at zero. Completeness gives the finite polynomial formula. It is triangular in increasing monomial degree with diagonal $\bar b^j$. If $b\ne0$, exactly one zero of $B$ is at zero, and $|b|$ is the product of the moduli of the other $N-1$ zeros, strictly between zero and one. The diagonal entries have distinct moduli. A triangular matrix with distinct diagonal entries has an eigenvector at each one (the shifted matrix is singular), and these eigenvectors are independent. Thus it is diagonalizable on $V_{m_0}$: conjugating its powers by an eigenbasis bounds the norm by the basis condition number times $|b|^k$. The eigenvector at $\bar b$ gives the matching lower bound; indeed $z$ itself is one.

For $b=0$, the $k$th composition iterate $B^{\circ k}$ has order $D=d^k$ at zero and nonzero leading coefficient, by substitution of leading terms (take the identity for $k=0$). Since $T^k$ is adjoint to composition with $B^{\circ k}$, the coefficient formula uses $(B^{\circ k})^j$. Its order is exactly $Dj$. Thus the $j$th output row on $V_{m_0}$ is zero for $j>m_0/D$, and otherwise has its first nonzero entry in column $Dj$. The distinct first columns make these rows independent: selecting columns $D,2D,\dots,\lfloor m_0/D\rfloor D$ leaves a triangular square submatrix with nonzero diagonal. This proves the rank and extinction assertions.
- [Adjoint preserves the operator norm](../../../operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md): since $U$ is an isometry, $T=U^*$ is a contraction and $TU=I$. Also $T$ fixes constants, preserves the integral and commutes with complex conjugation by the real positive fiber weights. On every trigonometric polynomial, the positive Fourier terms therefore decay to zero (or vanish in finitely many steps) and so do their negative-frequency conjugates, leaving only its mean. For arbitrary $f$, approximate by a trigonometric polynomial $h$ in $L^2$. The two approximation errors $\|T^k(f-h)\|_2$ and $\|\Pi(f-h)\|_2$ are each at most $\|f-h\|_2$ uniformly in $k$. This gives strong convergence. However, for any mean-zero unit vector $v$, the vector $U^k v$ is still mean-zero of norm one, and $T^k U^k v=v$. Thus $\|T^k-\Pi\|\ge1$; the reverse bound follows from $T^k-\Pi=T^k(I-\Pi)$ and orthogonality of the constant projection. The test inputs here can vary with $k$, as required for an operator-norm lower bound.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for complex Fourier coefficients, orthogonality and Parseval. The angular derivative weights, boundary measure invariance, finite-mode transfer formula, its decay and exact ranks, and the strong versus operator-norm conclusions are deductions here.
