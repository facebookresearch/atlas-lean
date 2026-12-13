# Which interlacing spectra come from a positive rank-one perturbation?

Let $A$ be a lower-semibounded self-adjoint operator with compact resolvent on an infinite-dimensional complex Hilbert space. Write its eigenvalues in nondecreasing order, with multiplicity, as $\lambda_1,\lambda_2,\ldots$. A nondecreasing real sequence $(\mu_n)_{n\ge1}$ is the complete eigenvalue list, with multiplicity, of

$$
 A_v=A+v\langle v,\cdot\rangle,\qquad D(A_v)=D(A),
$$

for some $v$ if and only if

$$
 \lambda_n\le \mu_n\le\lambda_{n+1}\quad(n\ge1),\qquad S:=\sum_{n\ge1}(\mu_n-\lambda_n)<\infty.
$$

The zero update is allowed; every realizing vector has $\|v\|^2=S$. No summability of the unperturbed resolvent is assumed.

For an explicit reconstruction, let $a_1<a_2<\cdots$ be the distinct base eigenvalues, $m_j$ their multiplicities, $P_j$ their orthogonal projections, $N_0=0$, $N_j=\sum_{i=1}^jm_i$, and $b_j=\mu_{N_j}$. Interlacing forces $m_j-1$ copies of $a_j$ in positions $N_{j-1}+1$ through $N_j-1$; the remaining entry satisfies $a_j\le b_j\le a_{j+1}$. For admissible data the function

$$
 D(z)=\prod_{j\ge1}\frac{b_j-z}{a_j-z}=1+\sum_{j\ge1}\frac{w_j}{a_j-z},\qquad z\notin\{a_1,a_2,\ldots\},
$$

has locally uniformly convergent product and sum. All realizing vectors, and only those, are obtained by choosing $P_jv$ arbitrarily in its eigenspace with squared norm

$$
 w_j=\lim_{z\to a_j}(a_j-z)D(z)=(b_j-a_j)\prod_{i\ne j}\frac{b_i-a_j}{a_i-a_j}.
$$

This formula includes zero weights and shared levels. In particular $w_j$ need not equal the individual ordered shift $b_j-a_j$.

## Depends on

- [Spectrum of the operator $z \mapsto \langle y, z \rangle\,x$ on a Hilbert space](spectrum-rank-one.md): inner products are linear in the second argument. The update sends $u$ to $\langle v,u\rangle v$, is bounded and self-adjoint, and has nonnegative quadratic form $|\langle v,u\rangle|^2$. Its rank is one unless $v=0$.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): $P_j$ is the spectral projection onto the whole eigenspace at $a_j$. Thus $w_j$ prescribes a mass, not a choice of eigenbasis inside a repeated level.

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): adding this bounded self-adjoint update leaves the adjoint domain unchanged: subtract its bounded functional in the adjoint test. Thus $A_v$ is self-adjoint on $D(A)$ and is bounded below by the same lower bound. For $R=(A-z)^{-1}$ the equation $(A_v-z)u=f$ reads $u=Rf-Rv\langle v,u\rangle$. Pairing with $v$ gives $(1+\langle v,Rv\rangle)\langle v,u\rangle=\langle v,Rf\rangle$. When the scalar denominator is nonzero the inverse is $f\mapsto Rf-Rv\langle v,Rf\rangle/(1+\langle v,Rv\rangle)$. At a real $z$ strictly below the lower bound, $R$ is positive and compact, so this denominator is at least one and the perturbed resolvent is compact as well. Compactness of the resolvent at one point implies it at every resolvent point by the resolvent identity.
- [Spectral theorem for compact normal operators](../compact-normal-hilbert-basis.md): the positive compact resolvent below the lower bound is injective. Its nonzero eigenvectors therefore form an orthonormal basis, with eigenvalues of finite multiplicity tending to zero. Inverting its eigenvalues and restoring the shift gives the eigenvalues of the original operator tending to $+\infty$. This applies to both $A$ and $A_v$, and also to the finite-section updates below.
- [Eigenbasis expansion of the Rayleigh form](../../eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form-eq-expansion.md): for any such operator its $n$th eigenvalue is the supremum, over $n-1$ orthogonality constraints, of the infimum of the Rayleigh form on unit domain vectors satisfying them. Indeed the first $n-1$ eigenvectors as constraints give the lower bound by expansion in the eigenbasis; for arbitrary constraints their common orthogonal complement meets the span of the first $n$ eigenvectors nontrivially, giving the upper bound. In particular order of forms on the common domain implies order of eigenvalues. Applying this to $A_v\ge A$ gives $\mu_n\ge\lambda_n$. For any $n-1$ constraints, inside the span of the first $n+1$ eigenvectors of $A$ impose those constraints **and** orthogonality to $v$. A unit vector remains; on it the perturbed form equals the original and is at most $\lambda_{n+1}$. Taking the supremum gives the other interlacing inequality. The same max–min formula shows that a bounded self-adjoint change of norm at most $d$ moves every ordered eigenvalue by at most $d$, by comparison with the two scalar shifts.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): let $Q_J=\sum_{j\le J}P_j$, $v_J=Q_Jv$, and write $\mu_n^{(J)}$ for the ordered spectrum of $A_{v_J}$. The difference of the two rank-one updates has norm at most $(\|v\|+\|v_J\|)\|v-v_J\|$, by expanding the difference and bounding each rank-one term. Thus $\mu_n^{(J)}\to\mu_n$ for each $n$. The finite-section operator splits into an updated finite block on $Q_JH$ and the unchanged restriction of $A$ on its complement. In the full ordered lists, all entries eventually agree: take a cutoff above both finite block spectra, and include the same complementary eigenvalues up to that cutoff in each list. Consequently the ordered shifts $\delta_n^{(J)}=\mu_n^{(J)}-\lambda_n$ are nonnegative, and their sum is the difference of the finite block traces, namely $\|v_J\|^2$. No assertion about the unrestricted trace of $A$ is being made.
- [Multiplicative matrix determinant lemma for invertible matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-determinant-lemma/det-add-vec-mul-vec-of-is-unit-det.md): for $z$ off the base spectrum the finite block determinant ratio is $1+\langle v_J,(A-z)^{-1}v_J\rangle$, by the rank-one determinant identity, using the conjugated row of $v_J$. The same ratio equals $\prod_n(\mu_n^{(J)}-z)/(\lambda_n-z)$: common complementary factors cancel even if a perturbed block eigenvalue moves past an unchanged level. This is a finite calculation for every $J$.
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): Fatou on the ordered nonnegative shifts gives $\sum_n\delta_n\le\|v\|^2$ for $\delta_n=\mu_n-\lambda_n$. To pass the determinant ratio to the limit, take a compact set $K$ disjoint from the base spectrum. The factors are $1+\delta_n^{(J)}/(\lambda_n-z)$. All prefix products are bounded by $\exp(\|v\|^2/\operatorname{dist}(K,\sigma(A)))$. For $n>N$ the distance $d_N=\inf_{n>N,z\in K}|\lambda_n-z|$ tends to infinity. Any tail product differs from one by at most $\exp(\|v\|^2/d_N)-1$, by expanding the product and bounding the factors in absolute value. The same estimates hold for the limiting shifts. The finitely many initial factors converge uniformly on $K$. Thus the full relative products converge locally uniformly to the desired product, and the scalar resolvents converge locally uniformly because $v_J\to v$ and $\|(A-z)^{-1}\|\le1/\operatorname{dist}(K,\sigma(A))$. Cancelling the forced copies of base levels yields

$$
 \prod_j\frac{b_j-z}{a_j-z}=1+\langle v,(A-z)^{-1}v\rangle=1+\sum_j\frac{\|P_jv\|^2}{a_j-z}.
$$

The final sum converges absolutely and locally uniformly off the poles by $\sum_j\|P_jv\|^2=\|v\|^2$. Multiplying by $a_j-z$ and taking the limit recovers the claimed weight. In the product calculation the tail after finitely many factors converges uniformly and is nonzero on a small closed disk about $a_j$: the tail estimate uses only the large base levels, not $a_j$. The finitely many factors at shared levels are therefore accounted for exactly, even when a would-be pole is removable.
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): for the converse start with any interlacing list of finite total upward shift. In a repeated block only $b_j$ can shift, and $S=\sum_j(b_j-a_j)$. Form $D_J(z)=\prod_{j=1}^J(b_j-z)/(a_j-z)$ with distinct denominators. Its partial fractions are $1+\sum_{i=1}^J w_{i,J}/(a_i-z)$, with

$$
 w_{i,J}=(b_i-a_i)\prod_{j\le J,\ j\ne i}\frac{b_j-a_i}{a_j-a_i}.
$$

Indeed these coefficients remove all poles and the difference from the stated partial fractions tends to zero at infinity. The coefficients are nonnegative: for $j<i$ both numerator and denominator are nonpositive with denominator strictly negative, and for $j>i$ their ratio is at least one. Comparing the coefficients of $(-z)^{-1}$ at infinity gives $\sum_{i\le J}w_{i,J}=\sum_{j\le J}(b_j-a_j)$. Set $w_{i,J}=0$ when $i>J$. Each $w_{i,J}$ increases weakly with $J$, because after the index appears all new factors are at least one. Its limit is the product $w_i$ in the statement; the tail convergence also follows directly from summability of the shifts. Monotone convergence for counting measure gives $\sum_i w_i=S$ with **no loss of mass at infinity**. In particular $\sum_i|w_i-w_{i,J}|\to0$. For data from an actual vector the weights have already been identified with $\|P_iv\|^2$, giving $S=\|v\|^2$.

For arbitrary admissible data the finite partial fractions now converge locally uniformly to $1+\sum_i w_i/(a_i-z)$, by the $\ell^1$ bound and positive distance to the base spectrum. The finite products converge to $D$ by the same tail estimate, with $S$ replacing $\|v\|^2$. Choose a vector of norm $\sqrt{w_i}$ in each $P_iH$, taking zero if $w_i=0$, and sum them to obtain $v\in H$. The forward result identifies the relative spectral product of $A_v$ with this same function $D$. At any finite real level the order of the relative product is the proposed multiplicity minus the original multiplicity (zeros have positive order, poles negative). To see this, isolate all factors with numerator or denominator at that level in a finite prefix; the tail is analytic and nonzero nearby by the tail bound. This applies equally to the actual perturbed list. Equality of the products therefore forces equality of both complete lists, including cancellations. Thus every such vector realizes the target, and the recovered masses exhaust the information in the two spectra about its components.

For instance, take base levels $1,3,5,\ldots$ with the first level double and the others simple. Prescribe $b_1=3$, $b_2=4$, and $b_i=a_i$ thereafter. The relative product reduces to $(4-z)/(1-z)$. The squared weight at $1$ is $3$ and that at $3$ is zero, although the ordered shift $b_2-a_2$ is $1$. One forced copy of $1$ remains, and the original eigenvector at $3$ is unaffected.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=153), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.4, Theorem 4.12, (4.41), and Corollary 4.13, printed p. 141, for the max–min principle and order monotonicity. Computing the resolvent of a self-adjoint rank-one perturbation is posed as an exercise in §6.1, Problem 6.4, printed p. 160. The inverse interlacing criterion, relative product limit, multiplicity bookkeeping, residue reconstruction and total-shift identity are deductions here.
