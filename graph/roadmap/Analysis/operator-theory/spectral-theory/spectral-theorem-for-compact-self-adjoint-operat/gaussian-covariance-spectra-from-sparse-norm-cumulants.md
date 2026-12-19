# Gaussian covariance spectra from sparse norm cumulants

Let $X$ be Gaussian in a separable real Hilbert space, with mean $m$ and positive semidefinite trace-class covariance $C$. For $Y=\|X\|^2$, suppose the exact cumulants $\kappa_k(Y)$ are known at a labeled **unbounded** subset $I\subset\{2,3,\ldots\}$. The orders need not be consecutive or regularly spaced. These data determine every distinct positive eigenvalue $\lambda$ of $C$, its multiplicity $d_\lambda$, and the squared length $a_\lambda=\|P_\lambda m\|^2$ of the mean projected onto its eigenspace. Conversely these quantities determine all cumulants of order at least two.

The kernel contributes only a deterministic shift to $Y$. Its mean component has squared length $a_0=\|P_{\ker C}m\|^2$, which is recovered if the first cumulant is also supplied. Even with that cumulant, the dimension of the kernel is not inferred from norm observations alone. For consecutive high orders there is an additional diagnostic: a signed adjacent $2\times2$ determinant distinguishes a top eigenspace carrying nonzero mean from a centered top above another positive level, and from a single centered positive level. It gives a top-eigenvalue estimate with exponentially small deterministic asymptotic error in all three cases. No fixed finite number of initial cumulants suffices without a rank bound, even when the two candidate Gaussian vectors are centered and have the same finite covariance rank.

## Depends on

- [Finiteness of large eigenvalues of a compact self-adjoint operator](finite-eigenvalues-of-ge.md): the positive spectrum can be ordered as a finite or decreasing countable sequence of distinct values, with only zero as a possible accumulation point. Each positive eigenspace is finite dimensional, and $\sum_\lambda d_\lambda\lambda=\operatorname{tr}C<\infty$. In particular there is a strict gap below each positive level. Define $b_\lambda=a_\lambda/\lambda$ for $\lambda>0$; the numbers $b_\lambda$ themselves need not be summable.

## Proof depends on

- [Moment-ratio gamma approximation to Gaussian quadratic form tails](../../../../Biology/statistical-genetics/association-tests/skat-variance-component-test/moment-matching-p-values-for-gaussian-quadratic-forms/moment-ratio-gamma-approximation-to-gaussian-quadratic-form-tails.md): the finite-dimensional forward cumulant formula for a Gaussian quadratic form is standard; here take the norm squared. A positive level contributes the sum of squares of independent normal coordinates of variance $\lambda$, with squared mean lengths summing to $a_\lambda$. Its log moment-generating function is

$$-\tfrac12 d_\lambda\log(1-2t\lambda)+\frac{t a_\lambda}{1-2t\lambda},$$

by the one-variable Gaussian integral and independence. Zero variance instead gives the constant contribution $a_0$ to $Y$.
- [Karhunen–Loève expansion of a Gaussian random series](../../../../Probability/bayesian-statistics/karhunen-loeve-expansion-of-a-gaussian-random-series.md): to pass to infinitely many levels, use the [Spectral theorem for compact self-adjoint operators (range decomposition form)](spectral-theorem-range-decomposition.md): combine orthonormal bases of all positive eigenspaces with one of $\ker C$ to obtain an orthonormal basis of the whole space. Finite families of centered coordinates are jointly Gaussian, and diagonal covariance gives independence. Every kernel coordinate has zero variance. Parseval gives $Y$ as $a_0$ plus the increasing sum of positive-level squared coordinates almost surely; its expected sum is finite by the trace and $\|m\|^2<\infty$. Conversely one can realize such a summable expansion with independent standard normals as in the linked Gaussian series. If $C\ne0$, fix any $0<r<1/(2\|C\|)$. The power series of the displayed logarithms and fractions converge absolutely and summably over all levels for $|t|\le r$: bounds are constant multiples of $d_\lambda\lambda$ and $a_\lambda$, respectively, by the geometric-series bound $2r\|C\|<1$. For $0<t\le r$ monotone convergence of the exponential of the partial squared norms gives the moment-generating function, whose logarithm is the sum of those terms plus $ta_0$. For $-r\le t\le0$ bounded convergence gives the same formula. Its convergent Taylor series can thus be differentiated coefficient by coefficient. In particular

$$\kappa_1(Y)=a_0+\sum_{\lambda>0}(d_\lambda\lambda+a_\lambda),\qquad A_k:=\frac{\kappa_k(Y)}{2^{k-1}(k-1)!}=\sum_{\lambda>0}(d_\lambda+k b_\lambda)\lambda^k\quad(k\ge2).$$

If $C=0$ the positive-level sum is empty and $Y$ is constant. Conversely a single zero $A_k$ at order $k\ge2$ implies $C=0$ by positivity.

**Recovering the levels along $I$.** Start with residual $R_k=A_k$ and subtract recovered positive levels exactly. If any remaining level exists let its largest value be $L$, with multiplicity $d$ and ratio $b=a_L/L$. The next smaller value $l$, if present, satisfies $q=l/L<1$. Writing $M=\sum_{\lambda<L} a_\lambda$ and $D=\sum_{\lambda<L}d_\lambda\lambda$, the remaining smaller-level terms satisfy

$$0\le R_k/L^k-d-kb\le (D+kM)l^{k-1}/L^k=O(kq^k).$$

If there is no smaller level this remainder is zero. Taking all limits along the *given* orders yields in succession

$$L=\lim R_k^{1/k},\qquad b=\lim\frac{R_k}{k L^k},\qquad d=\lim\left(\frac{R_k}{L^k}-kb\right).$$

Thus $a_L=Lb$ and one subtracts $(d+kb)L^k$ on $I$. A zero residual at any observed order means exhaustion for realizable data. Otherwise the argument repeats. In infinite rank every fixed positive level is reached after finitely many subtractions because above it there are only finitely many levels. This is identification from exact limits, not uniform numerical stability of the recursion.

The orthogonal decomposition shows exactly what is missing. Within each positive eigenspace any two mean vectors of the same length differ by an orthogonal change of coordinates, and the same is true in a kernel of a given dimension. Conversely the recovered positive blocks can be supplemented by any kernel of dimension consistent with the ambient space. If $\kappa_1(Y)$ was not supplied, the squared kernel mean length can be any nonnegative number when that kernel is nonzero; for a zero-dimensional kernel it must be zero. If it was supplied, subtract the recovered sum from $\kappa_1$ to obtain $a_0$; a positive value requires at least one kernel direction. A negative value is impossible. In particular an accumulation of positive levels at zero need not correspond to a zero eigenvector. For arbitrary proposed data one can test the outputs of the recursion: require positive decreasing levels, positive integer multiplicities, nonnegative $a_\lambda$, summable $\sum d_\lambda\lambda$ and $\sum a_\lambda$, and exact agreement of the resulting series at every supplied order (plus the kernel check if $\kappa_1(Y)=\mathbb E\|X\|^2$ is supplied). Stop only with all residuals zero or take the entire countable list. The Gaussian series constructs a model whenever these tests pass, in an ambient space admitting those multiplicities and kernel. This includes deterministic records.

**Consecutive orders: deciding which ratio to use.** Assume $C\ne0$, let $L$ now denote its top eigenvalue and use the signed determinant $H_k=A_{k+1}^2-A_k A_{k+2}$. If $b_L=b>0$, writing $A_k=L^k(d+kb+O(kq^k))$ gives

$$ H_k=L^{2k+2}\big(b^2+O(k^2q^k)\big).$$

Indeed $(d+(k+1)b)^2-(d+kb)(d+(k+2)b)=b^2$ and each crossed remainder is $O(k^2q^k)$. The error is identically zero without a second level. Thus $H_k>0$ eventually and $\sqrt{H_{k+1}/H_k}=L(1+O(k^2q^k))$. In contrast $A_{k+1}/A_k=L(1+b/(d+kb)+O(kq^k))$ has an algebraic bias.

If $b_L=0$ and there is a second level $l=qL$, put $e=d_l$ and $f=b_l$. Then $A_k/L^k=d+(e+kf)q^k+O(kr^k)$ with $r<q$ the ratio of the third level to $L$, taking the last term zero if absent. The same tail bound as above justifies this expansion even for infinitely many lower levels. Expanding the determinant, the terms linear in the second-level contribution give

$$ \frac{H_k}{L^{2k+2}}=d q^k\big(-(1-q)^2(e+kf)+2q(1-q)f\big)+O(kr^k+k^2 q^{2k}).$$

The bracket is eventually negative of order $k$ if $f>0$, and is strictly negative constant if $f=0$. Hence $H_k<0$ eventually. In this case use $A_{k+1}/A_k=L(1+O(k q^k))$. Finally if the top is centered and the only positive level, $A_k=dL^k$, $H_k=0$ at all orders and the ordinary ratio is exactly $L$. These alternatives apply to eventual signs; an isolated finite zero or transient sign need not diagnose the spectrum. Defining the estimate to use the determinant ratio when two successive determinants are positive and the ordinary ratio otherwise gives exponential convergence for every fixed nonzero covariance: for any $q<q'<1$ the polynomially weighted $q^k$ remainders are $O((q')^k)$. There is no uniform gap or noise assumption.

**Failure of finite initial data.** Prescribe a cutoff $K\ge1$ and set $p=K+1$. At the positive integer site $j+1$ for $0\le j\le p$, give one centered diagonal covariance multiplicity $\binom pj$ for even $j$ and the other this multiplicity for odd $j$, omitting sites of the opposite parity. Each has rank $2^{p-1}$ by the binomial theorem. For every $0\le k<p$, $\sum_{j=0}^p(-1)^j\binom pj(j+1)^k=0$ since a $p$th finite difference annihilates a polynomial of degree less than $p$. At $k=p$ the difference is $(-1)^p p!\ne0$. Thus their trace powers through order $K$ and all the corresponding norm cumulants, including the first, coincide, but the positive spectra are disjoint. Even knowing that common finite rank does not rescue this fixed cutoff in these examples.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.6, (6.6), printed p. 160, for the compact self-adjoint spectral decomposition; Lemma 6.15, (6.28), printed pp. 167–168, for the trace and its computation in an eigenbasis. The sparse inverse, determinant diagnostic and finite-data obstruction are deductions here.
