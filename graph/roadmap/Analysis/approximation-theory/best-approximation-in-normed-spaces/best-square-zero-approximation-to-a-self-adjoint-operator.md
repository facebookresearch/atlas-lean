# Best square-zero approximation to a self-adjoint operator

Let $A$ be a self-adjoint Hilbert–Schmidt operator on a separable infinite-dimensional complex Hilbert space. For an integer $r\ge0$, approximate $A$ in Hilbert–Schmidt norm by operators $X$ of rank at most $r$ satisfying $X^2=0$. The approximants need not be self-adjoint. Write $\alpha_j$ and $\beta_j$ for the positive eigenvalues of $A$ and $-A$, respectively, in nonincreasing order, counted with multiplicity, with a finite list continued by zeros. Put $d_j=(\alpha_j+\beta_j)/2$. Then

$$
 \inf_{\operatorname{rank}X\le r,\ X^2=0}\|A-X\|_{\rm HS}^2
 =\|A\|_{\rm HS}^2-\sum_{j=1}^r d_j^2.
$$

A zero used to pad a list need not be an eigenvalue. Let $k$ be the number of indices $1\le j\le r$ with $d_j>0$, and let $z$ be the total number of zero entries in the two lists $(\alpha_1,\ldots,\alpha_k)$ and $(\beta_1,\ldots,\beta_k)$. The infimum is attained **if and only if** $\dim\ker A\ge z$. When attained, every minimizer has positive singular values $d_1,\ldots,d_k$; an explicit one comes from pairing positive and negative eigenvectors, using actual kernel vectors where needed. For example, a positive injective diagonal operator with diagonal $1/j$ has no nearest such approximant for any finite $r\ge1$.

## Depends on

- [Squared Hilbert–Schmidt norm in a family](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-2.md): use the squared sum $\sum_e\|Ae\|^2$ in an orthonormal basis, here on a complex Hilbert space; it is finite and independent of that basis. Every finite-rank bounded operator is in this class. All inner products below are linear in the second variable.
- [Prefix sum of a finite real sequence](../../operator-theory/eigenvalue-inequalities/ky-fan-eigenvalue-inequality/eig-pref-sum.md): the spectral sums in the formula are prefix sums of the two ordered lists; zero means padding once the corresponding positive or negative spectral subspace is exhausted. In particular $z=0$ when $k=0$.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): a rank-$l$ competitor has singular form $X=\sum_{j=1}^l s_j u_j\langle v_j,\cdot\rangle$ with $s_1\ge\cdots\ge s_l>0$. The $v_j$ are an orthonormal basis of its initial space $(\ker X)^\perp$, and applying its polar isometry gives the orthonormal $u_j$ spanning its range. Since $X^2=0$ exactly when its range lies in its kernel, the two families are mutually orthogonal. Conversely such mutually orthogonal families give a square-zero operator for any singular coefficients $s_j\ge0$. With $a_j=\operatorname{Re}\langle u_j,Av_j\rangle$, evaluate the Hilbert–Schmidt sum in a basis starting with the $v_j$ to find

$$
 \|A-X\|_{\rm HS}^2=\|A\|_{\rm HS}^2+\sum_{j=1}^l(s_j^2-2s_j a_j).
$$

This explains why unconstrained singular-value truncation is not the approximation problem here.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): for an orthonormal $h$-frame $(e_i)$ one has $\sum_i\langle e_i,Ae_i\rangle\le\sum_{j\le h}\alpha_j$. Indeed in a compact self-adjoint eigenbasis each eigenvalue is weighted by the squared norm of the corresponding eigenvector’s projection onto the frame span. These weights are between zero and one and have total $h$. Dropping negative terms and filling the largest positive eigenvalues first gives the bound: if there are at least $h$ positive values the remaining positive tail is bounded by $\alpha_h$ times the unused weight among the first $h$; otherwise bound every positive weight by one. The sums converge absolutely since $A$ is bounded and their total weight is finite. The same result for $-A$ gives the lower bound $-\sum_{j\le h}\beta_j$ for $A$.

For two mutually orthogonal $l$-frames as above put $e_j^+=(u_j+v_j)/\sqrt2$, $e_j^-=(u_j-v_j)/\sqrt2$. These are again mutually orthogonal orthonormal families. Self-adjointness gives $2a_j=\langle e_j^+,Ae_j^+\rangle-\langle e_j^-,Ae_j^-\rangle$. Applying the two frame bounds to each prefix yields $\sum_{j\le h} a_j\le\sum_{j\le h}d_j$ for $1\le h\le l$. In particular no assumption on the signs of $a_j$ or their order is needed. Multiply the prefix inequalities by $s_h-s_{h+1}$, with $s_{l+1}=0$, then sum: $\sum_j s_j a_j\le\sum_j s_j d_j$. Extend $s_j$ by zero up to $r$. Completing squares in the cost gives the stronger bound

$$
 \|A-X\|_{\rm HS}^2\ \ge\ \|A\|_{\rm HS}^2-\sum_{j=1}^r d_j^2+\sum_{j=1}^r(s_j-d_j)^2.
$$

To see sharpness, choose mutually orthogonal eigenvectors $e_j^+,e_j^-$ having eigenvalues $\alpha_j,-\beta_j$ for each non-padded entry up to $k$. These choices respect multiplicities, with independent vectors also for repeated eigenvalues. For each padded slot choose a different orthogonal unit eigenvector of eigenvalue of magnitude at most $\epsilon$, orthogonal to all the chosen vectors. This is always possible: compactness leaves only finitely many eigenvectors outside $[-\epsilon,\epsilon]$, counting multiplicity, and removing finitely many from the infinite-dimensional remaining spectral space does not exhaust it. Form $u_j=(e_j^++e_j^-)/\sqrt2$, $v_j=(e_j^+-e_j^-)/\sqrt2$ and use $s_j=d_j$ up to $k$. Then $|a_j-d_j|\le\epsilon$, so the squared cost differs from the stated lower bound by at most $2\epsilon\sum_{j\le k}d_j$. Taking $\epsilon\downarrow0$ proves the infimum. If $\dim\ker A\ge z$, use distinct zero eigenvectors in all the padded slots; this construction then attains it.

Conversely suppose equality is attained. The completed-square bound forces $s_j=d_j$ for $j\le r$, hence $l=k$. If $k=0$, $X=0$ suffices. Otherwise $s_k>0$, so the last prefix inequality, whose multiplier is $s_k$, must be an equality. Both frame bounds producing that inequality must separately be equalities. If the positive list contains only $p_+<k$ actual entries, the positive-side equality requires every positive eigenvector to have projection weight one onto the plus frame span, and every negative eigenvector weight zero: in dropping negative terms and bounding all positive weights by one, all losses are nonnegative. Hence that span contains the positive eigenspace and its remaining $k-p_+$ dimensions lie in $\ker A$. The minus frame gives the corresponding conclusion for an exhausted negative list by applying the same reasoning to $-A$. The two frame spans are orthogonal, so their required zero dimensions can be added, giving $\dim\ker A\ge z$. This argument uses whole eigenspaces on an exhausted side and imposes no artificial simplicity assumption. For $A=\operatorname{diag}(1/j)$ on $\ell^2$ the squared eigenvalues sum to a finite number, but all $r$ minus slots are padded and the kernel is zero; the formula is an infimum only.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorems 6.6–6.7, printed pp. 160–161, for the compact self-adjoint spectral decomposition and compact-operator singular form; §6.3, Lemma 6.11, printed p. 165, for the Hilbert–Schmidt basis formula. The paired-frame estimate, rank-constrained square-zero distance, approximating construction and kernel criterion for attainment are deductions here.
