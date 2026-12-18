# Nearest commuting projection pairs at fixed common rank

Let $P,Q$ be rank-$n$ orthogonal projections on $\mathbb C^{2n}$, $n\ge1$. Let $0\le\theta_1\le\cdots\le\theta_n\le\pi/2$ be the principal angles of their ranges, counted with multiplicity: the numbers $\cos\theta_i$ are the singular values of the matrix of inner products between orthonormal bases of the two ranges. Fix positive weights $a,b$. For each $0\le k\le n$ minimize

$$E_k=\min_{P',Q'}\big(a\|P-P'\|_{HS}^2+b\|Q-Q'\|_{HS}^2\big)$$

over commuting orthogonal projections $P',Q'$, both of rank $n$, whose ranges intersect in dimension $k$. The input projections need not commute. Set

$$h_\pm(\theta)=\sqrt{a^2+b^2\mathbin{\pm}2ab\cos(2\theta)}.$$

Then the minimum, including $k=0,n$, is

$$E_k=n(a+b)-\sum_{i=1}^k h_+(\theta_i)-\sum_{i=k+1}^n h_-(\theta_i).$$

One optimal pair agrees on the first $k$ principal planes (one common line on each) and selects opposite lines on all remaining planes. No competitor mixing the planes can improve the cost. The equality test below includes all minimizers, even at ties and when a block to be optimized is zero. Conversely the list $E_0,\ldots,E_n$ for just one fixed pair of positive weights determines all the principal angles, hence the original ordered projection pair up to simultaneous unitary equivalence.

## Depends on

- [Squared Hilbert–Schmidt norm of a matrix](../../compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md): the cost uses the sum of squared matrix entries in an orthonormal basis, equivalently $\|M\|_{HS}^2=\operatorname{tr}(M^*M)$. There is no normalization by dimension. In particular two orthogonal rank-one projections onto orthogonal lines have squared distance two.

## Proof depends on

- [Ky Fan maximum principle (upper bound)](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/trace-le-sum-eigenvalues.md): the trace maximum principle will apply to the space where the two proposed projections agree. We give the diagonal-weight argument for complex Hermitian matrices, including the equality test; the linked statement is the real symmetric upper bound.

**Principal planes.** Applying [Singular value decomposition of a complex matrix](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md) to the cross-Gram matrix of the two ranges, choose orthonormal bases $e_i$ of $\operatorname{ran}P$ and $f_i$ of $\operatorname{ran}Q$ with $\langle e_i,f_j\rangle=\delta_{ij}\cos\theta_i$. When $\sin\theta_i>0$ put $g_i=(f_i-\cos\theta_i\,e_i)/\sin\theta_i$. These vectors are orthonormal in $\ker P$. At zero angles $f_i=e_i$; complete the $g_i$ arbitrarily to a basis of $\ker P$ at the corresponding unused indices. Each added vector is orthogonal to every $f_j$: these are either $e_j$ or combinations of $e_j$ and a previously constructed $g_j$. The added vectors therefore span $\ker P\cap\ker Q=(\operatorname{ran}P+\operatorname{ran}Q)^\perp$. Then each orthogonal plane $\operatorname{span}(e_i,g_i)$ reduces both projections. On it $P,Q$ project onto $e_i$ and $\cos\theta_i\,e_i+\sin\theta_i\,g_i$. This also covers $\theta_i=\pi/2$. Consequently the angles with their multiplicities classify the pair in the dimensions prescribed here.

Write $S=2P-I$, $T=2Q-I$ and similarly $S',T'$ for a competitor. They are Hermitian unitaries. The objective is $n(a+b)-\tfrac12\operatorname{tr}(aSS'+bTT')$, by expanding the two squared distances. In a principal plane, $S=\operatorname{diag}(1,-1)$ and $T$ has diagonal entries $\cos(2\theta_i),-\cos(2\theta_i)$ and both off-diagonal entries $\sin(2\theta_i)$. Thus $A=aS+bT$ and $B=aS-bT$ are traceless on each plane and their squares are respectively $h_+(\theta_i)^2 I$ and $h_-(\theta_i)^2 I$. In particular $|A|,|B|$ are scalar on each plane, although $A$ and $B$ need not commute.

**Trace bound for an arbitrary competitor.** The commuting $S',T'$ split the space into the four simultaneous sign spaces $H_{++},H_{--},H_{+-},H_{-+}$, in that order. Their dimensions must be $k,k,n-k,n-k$, by the two ranks and ambient dimension. Let $J$ project onto $H_{++}\oplus H_{--}$, the agreement space of dimension $2k$. On it $T'=S'$ and elsewhere $T'=-S'$. Since $|A|\pm A$ and $|B|\pm B$ are positive semidefinite, summing on these four spaces gives

$$ \operatorname{tr}(aSS'+bTT')\le\operatorname{tr}|B|+\operatorname{tr}\big(J(|A|-|B|)\big).$$

For example, the discrepancy on $H_{++}$ is the trace of $|A|-A$ against its orthogonal projection; on $H_{--}$ it is the trace of $|A|+A$, and on $H_{+-},H_{-+}$ it is the analogous pair for $B$. No reduction of a principal plane by $J$ was assumed.

Put $D=|A|-|B|$. In its eigenbasis $\operatorname{tr}(JD)=\sum_l d_l w_l$ with $w_l=\langle u_l,J u_l\rangle\in[0,1]$ and $\sum_l w_l=\operatorname{tr}J=2k$, since in a basis adapted to its range and kernel $J$ has $2k$ ones and the remaining entries zero on its diagonal. This is at most the sum of the $2k$ largest $d_l$, by transferring weight from smaller to larger values. Each eigenvalue $h_+(\theta_i)-h_-(\theta_i)$ occurs twice in the principal-plane list, and that difference decreases strictly with $\theta_i$: $\cos(2\theta_i)$ decreases and the difference of square roots is strictly increasing in that cosine. Thus the trace bound is at most $2\sum_{i\le k}h_+(\theta_i)+2\sum_{i>k}h_-(\theta_i)$. This proves the lower bound on squared distance for arbitrary commuting pairs.

**Attainment and all equality cases.** Choose the first $k$ planes for agreement. On each take $S'=T'$ with the positive eigenline of $A$ assigned sign $+$ and its negative eigenline sign $-$. If $A=0$ there, any orthogonal split into two lines works. On the remaining planes take $S'=-T'$ using the positive and negative eigenlines of $B$ for $S'$, again splitting arbitrarily if $B=0$. Put $P'=(I+S')/2$, $Q'=(I+T')/2$. These projections commute with each other, have the required ranks, and attain both bounds. Ties in assigning the planes can be broken arbitrarily.

Here is an intrinsic test that does not presume a minimizer respects a chosen principal-plane basis. For a feasible pair, if $0<k<n$ let $d_*$ be the $2k$th largest eigenvalue of $D$. Require

$$ E_D((d_*,\infty))\mathbb C^{2n}\ \subseteq\ \operatorname{ran}J\ \subseteq\ E_D([d_*,\infty))\mathbb C^{2n}.$$

For $k=0,n$ simply use $J=0,I$ respectively. This is exactly equality in the diagonal-weight bound: the weights above the cutoff must be one and those below zero. For an orthogonal projection such weights mean inclusion and orthogonality, respectively. In addition require the four sign spaces, in the order given above, to lie in

$$ \ker(|A|-A),\quad\ker(|A|+A),\quad\ker(|B|-B),\quad\ker(|B|+B),$$

respectively. A positive matrix has zero trace against a projection exactly when it annihilates that projection's range, by taking a sum of nonnegative diagonal entries or a squared norm of its positive square root. The four inclusions are therefore necessary and sufficient for equality in the first trace bound. Together with the cutoff test they give all minimizers, permitting mixing inside a tie only when the sign and dimension conditions still hold. A zero block lies in both sign kernels; one must not impose a unique choice of eigenlines there.

**Reading the angles from costs.** Subtraction gives $E_i-E_{i-1}=h_-(\theta_i)-h_+(\theta_i)$ for each $1\le i\le n$. This is strictly increasing as a function of $\theta_i$ on $[0,\pi/2]$, also when $a=b$ and a square root vanishes at an endpoint. Each increment therefore recovers its angle uniquely; equal increments give the angle multiplicities. For example with $a=b=1$ the increment is $2(\sin\theta_i-\cos\theta_i)$. In particular rank alone does not specify the approximation cost.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, for the orthogonal projection convention, and Lemma 6.15, (6.28), printed pp. 167–168, for computing the trace in an orthonormal basis. The rank–trace identity for an orthogonal projection is posed as an exercise in Problem 6.10, printed p. 169; only its finite-dimensional case is used here. The fixed-common-rank approximation, equality test and inverse from successive costs are deductions here.
