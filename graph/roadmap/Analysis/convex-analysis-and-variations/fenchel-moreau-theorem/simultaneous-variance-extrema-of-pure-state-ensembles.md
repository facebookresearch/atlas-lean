# Simultaneous variance extrema of pure-state ensembles

Let $\rho$ be a positive trace-one operator of finite rank $r$ on a complex Hilbert space, let $E=\operatorname{ran}\rho$, let $P$ project orthogonally onto $E$, and put $R=\rho|_E>0$. An ensemble is a finite or countable decomposition $\rho=\sum_i p_i\psi_i\psi_i^*$ with $p_i>0$ and $\|\psi_i\|=1$. For a self-adjoint observable $A$ assume $E\subset D(A)$; it need not preserve $E$ or be bounded on the ambient space. Write $V_A$ for the ensemble average of $\|A\psi_i\|^2-\langle\psi_i,A\psi_i\rangle^2$, **not** the variance taken after mixing. Inner products are linear in the second argument.

Set $A_E=PA|_E$, $X_A=R^{1/2}A_E R^{1/2}$, $m_A=\operatorname{tr}X_A$, and $M_A=\|(A|_E)R^{1/2}\|_{\rm HS}^2$. Define the Hermitian matrix $Y_A$ on $E$ by

$$ RY_A+Y_A R=2X_A.$$

The interval of attainable values of $V_A$ is $[L_A,U_A]$, where

$$ L_A=M_A-\operatorname{tr}(R Y_A^2),\qquad U_A=M_A-m_A^2.$$

Every point of the interval is realized by exactly $r$ pure states, the smallest possible ensemble size. The one-observable convex-roof value is classical. The following statements concern **which ensembles** give the endpoints for more than one observable.

- A common minimizing ensemble for $A,B$ exists if and only if $[Y_A,Y_B]=0$. Write $\Delta_A$ for the spectral diameter of $Y_A$, and likewise for $B$. Every ensemble satisfies the quantitative obstruction

$$ (V_A-L_A)+(V_B-L_B)\ \ge\ \frac{\lambda_{\min}(R)\,\|[Y_A,Y_B]\|_{\rm HS}^2}{\Delta_A^2+\Delta_B^2}.$$

Interpret the right side as zero if both diameters vanish. The criterion uses the two transformed compressions, not an ambient commutator of possibly unbounded operators.
- For any two observables there is always a common **maximizing** ensemble with $r$ members. This is false in general for three observables, even without a cardinality restriction. When two minima are compatible, $r$ members suffice there too.

Only the common finite-dimensional domain condition $E\subset D(A)\cap D(B)$ is required; no products of the unbounded observables are taken.

## Depends on

- [Frame operator](../../hilbert-spaces/frames-in-hilbert-spaces/frame-operator.md): on the support space a Parseval frame $(v_i)$ means $\sum_i v_i v_i^*=I_E$. The linked definition is for a finite family. Here countable frames are allowed, and the sum is the limit of the positive partial sums on $E$.

## Proof depends on

For each $i$, testing the ensemble identity against vectors in $E^\perp$ shows $\psi_i\in E$, since all summands are nonnegative and $p_i>0$. The partial sums of $\sum_i p_i\psi_i\psi_i^*$ converge in trace norm (the positive tail has trace $\sum_{i>N}p_i\to0$). Conjugating on $E$ by $R^{-1/2}$ therefore gives $\sum_i v_i v_i^*=I_E$ for $v_i=R^{-1/2}\sqrt{p_i}\psi_i$. Conversely, discard zero frame vectors, set $p_i=\|R^{1/2}v_i\|^2$ and $\psi_i=R^{1/2}v_i/\sqrt{p_i}$. Conjugating the frame identity by $R^{1/2}$ recovers $\rho$, and taking the trace gives $\sum_i p_i=1$.

- [Fenchel–Moreau theorem](fenchel-moreau.md): to relate the optimization to convex envelopes, work on the real vector space of Hermitian matrices on $E$. On rank-one trace-one projections put the pure variance function $f$, and off them extend it by $+\infty$. Its finite graph over the pure projections is compact: these projections form a compact set, and $A|_E$ is bounded as a map to the ambient Hilbert space. By [Convex hull of a compact set is compact](../../../Geometry/convex-geometry/straszewicz-s-theorem/convex-hull-of-compact.md), its convex hull is compact in the finite-dimensional real space of Hermitian matrices on $E$ times $\mathbb R$. Adding the upward vertical ray gives a closed convex epigraph, whose lower boundary over the state space is exactly the least average over finite pure decompositions. Countable ensembles cannot improve it: their barycenters of graph points lie in that same compact convex hull, by approximation by finite convex combinations. The lower boundary, extended by $+\infty$ outside the state space, is the greatest lower-semicontinuous convex minorant, equivalently $f^{**}$ by Fenchel–Moreau (or by equality of its conjugate with $f^*$, since affine minorants are unchanged). Applying the same construction to the *negative* pure variance, also extended by $+\infty$ off pure projections, and negating the lower boundary gives the upper concave roof.

For the actual values, in any corresponding frame put $a_i=\langle v_i,X_Av_i\rangle/p_i$. These are the individual means and $\sum_i p_i a_i=m_A$. Also $\sum_i p_i\|A\psi_i\|^2=M_A$ by the frame identity, so $V_A=M_A-\sum_i p_i a_i^2$. All the sums converge, since the unit vectors lie in the fixed finite support space. The defining equation for $Y_A$ is uniquely solvable: in an eigenbasis of $R$ with eigenvalues $r_j>0$, its entries are $2(X_A)_{jk}/(r_j+r_k)$. In particular $\operatorname{Re}\langle R^{1/2}v,R^{1/2}Y_Av\rangle=\langle v,X_Av\rangle$. Expanding squared norms and using the frame identity again gives the two exact deficits

$$V_A-L_A=\sum_i\|R^{1/2}(Y_A-a_i I)v_i\|^2,\qquad U_A-V_A=\sum_i p_i(a_i-m_A)^2.$$

Indeed $a_i$ minimizes $\|R^{1/2}(Y_A-z I)v_i\|^2$ over real $z$, and the sum of the constant terms is $\operatorname{tr}(R Y_A^2)$. Since $R$ is invertible on $E$, equality at the lower endpoint holds precisely for frames consisting of eigenvectors of $Y_A$. An orthonormal eigenbasis gives attainment. For two observables a common minimizing frame therefore spans $E$ by common eigenvectors, so their commutator vanishes. Conversely two commuting Hermitian matrices on $E$ have a common orthonormal eigenbasis (diagonalize the second on each eigenspace of the first).

**Quantitative incompatibility.** Let $y_i=\langle v_i,Y_Av_i\rangle/\|v_i\|^2$, and define $z_i$ similarly for $Y_B$. The unweighted residual $\|(Y_A-y_i I)v_i\|$ is smallest over real scalars; hence $\lambda_{\min}(R)$ times its square is at most the $i$-th lower-deficit term. Each $y_i$ lies in the spectral interval of $Y_A$, so $\|Y_A-y_i I\|\le\Delta_A$, and similarly for $z_i$. Subtracting scalar multiples of the identity does not affect the commutator. Its action on $v_i$ thus has norm at most

$$\Delta_A\|(Y_B-z_i I)v_i\|+\Delta_B\|(Y_A-y_i I)v_i\|.$$

Square, use the two-term Cauchy–Schwarz inequality, and sum. The frame identity gives $\sum_i\|[Y_A,Y_B]v_i\|^2=\|[Y_A,Y_B]\|_{\rm HS}^2$. This proves the stated obstruction independent of the size of the ensemble.

**Leakage from the support.** In the eigenbasis $(e_j)$ of $R$, put $A_{jk}=\langle e_j,Ae_k\rangle$. The compression omits components of $Ae_j$ outside $E$. In particular

$$L_A=\sum_j r_j\|(I-P)Ae_j\|^2+\frac12\sum_{j,k}\frac{(r_j-r_k)^2}{r_j+r_k}|A_{jk}|^2.$$

Indeed $M_A$ is the displayed leakage plus $\sum_{j,k}r_k|A_{jk}|^2$. Subtract $\operatorname{tr}(RY_A^2)$ using $(Y_A)_{jk}=2\sqrt{r_jr_k}A_{jk}/(r_j+r_k)$ and average each term with its index reversal to obtain the formula. The upper endpoint uses the *same* $M_A$, including leakage. This derivation never assumes $e_j\in D(A^2)$ or forms $A^2 e_j$.
- [Toeplitz–Hausdorff theorem](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/toeplitz-hausdorff.md): the upper deficit vanishes exactly when every state in the ensemble has the common mean $m_A$. For simultaneous upper equality form the two traceless Hermitian matrices $D_A=X_A-m_A R$, $D_B=X_B-m_B R$. There is an orthonormal basis with both diagonals identically zero: the numerical range of $D_A+iD_B$ is convex and contains zero, since the diagonal entries in any orthonormal basis have arithmetic mean zero. Choose a unit vector realizing zero. Compress to its perpendicular space; the compression is still traceless, so induction on the dimension gives the remaining vectors. Real and imaginary parts yield the two zero diagonals (using the conjugate inner-product convention for the numerical range makes no difference at zero). Taking this basis as the frame makes both upper deficits zero, and uses exactly $r$ nonzero ensemble states.

For a single observable, connect a lower-endpoint orthonormal frame to an upper-endpoint one by a continuous path of orthonormal frames: their change-of-basis unitary can be diagonalized and its eigenvalue angles traversed continuously from zero. Along this path the ensemble average varies continuously by the formulas above; every denominator $p_i$ is at least $\lambda_{\min}(R)>0$. The intermediate value theorem supplies every value between the endpoints. Fewer than $r$ rank-one summands cannot sum to a rank-$r$ matrix.

For the three-observable obstruction take $\rho=I/2$ on $\mathbb C^2$ and the three Pauli observables with pure means $2\operatorname{Re}(\bar u v)$, $2\operatorname{Im}(\bar u v)$ and $|u|^2-|v|^2$ in a unit vector $(u,v)$ (the matrices have off-diagonals $1,1$ and $-i,i$, and the third is $\operatorname{diag}(1,-1)$). All three mixed means are zero. The sum of squares of the three pure means is $(|u|^2+|v|^2)^2=1$. No pure state can have all three means zero, so no ensemble sharing all three upper endpoints exists.

## Related topics

- [Convex-roof characterization of quantum Fisher information for rank-2 states](../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-metrology-and-fisher-information/convex-roof-characterization-of-quantum-fisher-information.md): the linked result identifies the one-observable convex roof with one quarter of the quantum Fisher information for rank-two states with zero observable diagonal in the state eigenbasis. The question here is simultaneous optimization for a fixed ensemble, with arbitrary finite support rank.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for expectations and pure-state variance; §6.3, Lemma 6.15, (6.28), printed pp. 167–168, for the basis-independent trace. The equivalence of commutation and the existence of a common orthonormal eigenbasis for self-adjoint operators with pure point spectrum is posed as an exercise in Problem 4.5, printed p. 138; only the finite-dimensional case for $Y_A,Y_B$ is used and proved here. The transformed-frame deficit and the simultaneous-extremum, commutator-gap, cardinality and support-leakage conclusions are deductions here.
