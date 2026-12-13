# Best scalar approximation and maximal vector variance

Let $T$ be a bounded operator on a nonzero complex Hilbert space $H$, with inner product linear in the second entry. For a unit vector $x$ put $q_x=\langle x,Tx\rangle$ and $v_T(x)=\|Tx\|^2-|q_x|^2$. There is a unique $c_0\in\mathbb C$ minimizing $\|T-cI\|$. Writing $d=\|T-c_0 I\|$, one has

$$
 d^2=\sup_{\|x\|=1} v_T(x),\qquad \|T-cI\|^2\ge d^2+|c-c_0|^2\quad(c\in\mathbb C).
$$

Every sequence of unit vectors with $v_T(x_j)\to d^2$ has $q_{x_j}\to c_0$. A unit vector attains the supremum precisely when $q_x=c_0$ and $\|(T-c_0I)x\|=d$.

For the commutator map $D_T(X)=TX-XT$ on the bounded operators, let $P_x$ denote the orthogonal projection onto $\mathbb C x$ and $R_x=2P_x-I$. Then

$$
 \|D_T\|=\sup_{\|X\|\le1}\|TX-XT\|=\sup_{\|x\|=1}\|TR_x-R_xT\|=2d.
$$

These assertions do not assume $T$ is normal, compact, or norm attaining. The best scalar exists even when no unit vector attains the variance supremum and no reflection in a line attains the commutator supremum.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md): the distance is measured in operator norm to the subspace $\mathbb C I$. For $D_T$ we use the induced operator norm on maps from $\mathcal B(H)$ to itself.
- [Normalized variance of an observable](../../operator-theory/bounded-operators/robertson-schr-dinger-uncertainty-relation/variance.md): $v_T(x)$ is the squared norm of the centered vector $Tx-q_x x$. It is the usual observable variance for self-adjoint $T$; its definition here for arbitrary $T$ uses $\|Tx\|^2$, not the expectation of $T^2$.
- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): $P_xTx=q_x x$. Orthogonal decomposition gives $\|(T-cI)x\|^2=v_T(x)+|q_x-c|^2$ for every unit $x$ and every scalar $c$. In particular $v_T$ is unchanged by scalar shifts, and $M:=\sup_{\|x\|=1}\sqrt{v_T(x)}$ is finite and at most $\inf_c\|T-cI\|$.

## Proof depends on

- [Existence of best approximations in finite-dimensional subspaces](exists-best-approximation-of-finite-dime.md): first test on any nonzero finite-dimensional input space $F\subset H$. Let $J:F\to H$ be inclusion. In $\mathcal B(F,H)$ there exists a scalar $c_F$ minimizing the distance from $T|_F$ to $\mathbb C J$, a finite-dimensional subspace. Set $S=T|_F-c_F J$ and $d_F=\|S\|$. No invariance of $F$ under $T$ is being assumed.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): on $F$ the positive matrix $S^*S$ has an orthonormal eigenbasis. Expanding a unit vector in it shows that $\|Sx\|=d_F$ exactly on the unit sphere of the top eigenspace $E=\ker(S^*S-d_F^2 I_F)$. In particular $E\ne0$, including when $S=0$.
- [Toeplitz–Hausdorff theorem](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/toeplitz-hausdorff.md): consider $W=\{\langle x,Sx\rangle:x\in E,\ \|x\|=1\}$. This is convex by Toeplitz–Hausdorff for the compression $P_E S|_E:E\to E$: taking $P_E$ leaves the displayed inner products unchanged, and using the opposite order of the two inner-product entries merely conjugates the numerical range. Also $W$ is compact by finite dimensionality. If $0\notin W$, let $w$ be a point of $W$ nearest zero and put $u=w/|w|$. Minimizing the squared modulus on the segment from $w$ to each $z\in W$ gives $\operatorname{Re}(\bar u z)\ge |w|>0$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): under this separation assumption, take $t_j>0$ decreasing to zero. The unit sphere of $F$ is compact, so choose unit $x_j\in F$ attaining $\|S-t_j u J\|\ge d_F$ by minimality of $c_F$. Then $d_F-t_j\le\|Sx_j\|\le d_F$. A convergent subsequence limits to a unit $x\in E$. Expanding $\|(S-t_j u J)x_j\|^2\ge d_F^2\ge\|Sx_j\|^2$ gives $\operatorname{Re}(\bar u\langle x_j,Sx_j\rangle)\le t_j/2$. Passing to the limit contradicts the strict separation. Hence some unit $x_F\in E$ has $\langle x_F,Sx_F\rangle=0$. Its variance is $\|Sx_F\|^2=d_F^2$, so $d_F\le M$ for every such $F$.
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md): for every unit $x\in H$ let $C_x=\{c:\|(T-cI)x\|\le M\}$. The orthogonal decomposition above makes it a closed disk centered at $q_x$, possibly a singleton. Any finite set of unit vectors spans some $F$, and then $c_F$ lies in all their disks because $d_F\le M$. The disks thus have a common point: in one fixed compact disk, failure of intersection would give an open cover by the complements of the other disks, hence a finite subcover, contrary to the finite intersection property. A common scalar $c_0$ has $\|T-c_0I\|\le M$. The reverse bound already proved shows $d=M$.

For a maximizing sequence the inequality $v_T(x_j)+|q_{x_j}-c_0|^2\le d^2$ forces $q_{x_j}\to c_0$. For every other scalar $c$, take the limit in $\|T-cI\|^2\ge v_T(x_j)+|q_{x_j}-c|^2$. This gives the quadratic growth bound and proves uniqueness without presuming that the operator space is strictly convex. For a single unit vector the same decomposition at $c_0$ proves precisely the stated attainment criterion.
- [Numerical range](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-range.md): the expected value $q_x$ controls what the reflection in $\mathbb C x$ detects: $(TR_x-R_xT)x=2(Tx-q_x x)$. Each reflection is unitary, so its norm is one. Conversely replacing $T$ by $T-c_0I$ leaves every commutator unchanged and gives $\|TX-XT\|\le2d\|X\|$. Taking suprema and using $M=d$ proves the whole norm identity.
- [Norm of a multiplication operator on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md): on $H=L^2((-1,1),dt)$ let $Tf(t)=tf(t)$. The norm of $T-cI$ is the essential supremum of $|t-c|$, at least $\max(|1-c|,|-1-c|)$ by approaching the two endpoints. At zero it is one; averaging the two squared endpoint distances gives $1+|c|^2$. Thus $d=1$ and $c_0=0$. Every unit $f$ has $\|Tf\|^2<1$, since $(1-t^2)|f(t)|^2$ has positive integral. Hence $v_T(f)<1$. For this self-adjoint $T$, the commutator with $R_f$ has zero diagonal blocks on $\mathbb C f\oplus f^\perp$ and off-diagonal blocks equal, up to opposite signs, to $2(I-P_f)TP_f$ and its adjoint. Their norms agree and their domains and images are orthogonal, so $\|D_T(R_f)\|=2\|(I-P_f)Tf\|<2$. Neither supremum over unit vectors is a maximum.

## Related topics

- [Birkhoff–James orthogonality](../../banach-spaces/geometry-of-banach-spaces/birkhoff-james-orthogonality/birkhoff-james-orthogonal.md): being a best scalar shift says the centered operator is Birkhoff–James orthogonal to the identity; the variance formula also supplies unit-vector tests for this particular approximation problem.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for expectation and centered mean-square deviation of an observable in a unit state; §2.2, (2.14), printed p. 66, for the operator norm, and the example after (2.15), printed pp. 66–67, for the norm of a multiplication operator. The maximal centered variance formula for arbitrary bounded operators, the unique best scalar and its quadratic growth bound, the commutator formula and the nonattainment example are deductions here.
