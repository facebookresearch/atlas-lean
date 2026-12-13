# Positive operators from relative variance readings

Let $T$ be a bounded positive **injective** operator on a nonzero complex Hilbert space. For a labeled positive trace-class state $\rho$ of trace one the only reading is the dimensionless number

$$R_T(\rho)=\frac{\operatorname{tr}(\rho T^2)}{\operatorname{tr}(\rho T)^2}.$$

It is one plus the variance divided by the square of the mean. Neither individual moment is measured. Fix any one known reference state $\sigma$; it need not be faithful. For each unit vector $x$ write $P_x$ for its rank-one projection and measure the four states $(1-t)\sigma+tP_x$ at $t=0,1/3,2/3,1$. The reading at zero is shared by all probes.

These measurements determine exactly $T/\operatorname{tr}(\sigma T)$. No positive lower spectral bound is needed for identification. All positive multiples of $T$ give the same readings, even if every state is measured. In complex dimension $d$, it suffices to use $d^2$ specified pure probes and their two reference mixtures each, at most $1+3d^2$ readings in all.

**Stability.** Suppose $T,S$ are boundedly invertible and each has condition number at most $K\ge1$, i.e. its maximum spectral value divided by its minimum spectral value is at most $K$. Let $\epsilon$ be the supremum of the absolute reading errors over the indicated four weights and **all** unit $x$. Then

$$\left\|\frac{T}{\operatorname{tr}(\sigma T)}-\frac{S}{\operatorname{tr}(\sigma S)}\right\|\le [54(K+1)K^4]^{1/3}\,\epsilon^{1/3}.$$

The constant is independent of dimension; no commutativity of $T$ and $S$ is assumed. The exponent, not the displayed prefactor, is sharp for every $K>1$, even with all mixed states available and in dimension two. The bound using all unit vectors is distinct from the finite exact-recovery statement.

**Scalar inversion.** For each $x$, call the two endpoint readings $b=R_T(\sigma)$ and $a=R_T(P_x)$, and the interior readings $y_t$. Find the common **positive** root $z$ of the two equations

$$ y_t(1-t+tz)^2=(1-t)b+ta z^2,\qquad t=1/3,2/3.$$

For actual data there is exactly one: it is the unknown mean ratio $z=\langle x,Tx\rangle/\operatorname{tr}(\sigma T)$. Solve either quadratic (allowing a linear equation) and keep the positive root satisfying the other. Neither equation is identically zero because the coefficient of the linear power of $z$ on the left is positive. No choice of eigenbasis of the unknown operator or differentiation of measured data is required.

## Depends on

- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-ideal-and-cyclic-trace.md): the trace makes both moments linear in the state. On writing a state in its spectral ensemble, its mean is a weighted sum of strictly positive vector means: $\langle x,Tx\rangle=\|T^{1/2}x\|^2>0$ for unit $x$. Hence every denominator is positive, including for states supported near a spectral endpoint zero. Also $R_T(\rho)\ge1$ since $\operatorname{tr}(\rho(T-\operatorname{tr}(\rho T)I)^2)\ge0$.

## Proof depends on

- [Operator variance as weighted squared deviation of eigenvalues](variance-eq-weighted-sum-sq.md): the variance subtracts the *squared mean* from the second moment; its weighted-eigenvalue form on finite real systems is a special case. For the present probes the two moments, not the variance itself, average linearly. After dividing out the reference mean, the predicted mixture reading is $f_z(t)=N_z(t)/D_z(t)^2$, where $D_z(t)=1-t+tz$ and $N_z(t)=(1-t)b+ta z^2$. This proves existence of the scalar root.

For uniqueness and stability take positive $z,w$ and initially use the **same** $a,b$ in both curves. Form the cubic (degree at most three)

$$P(t)=N_z(t)D_w(t)^2-N_w(t)D_z(t)^2.$$

It vanishes at both endpoints. It satisfies the algebraic identity

$$a(z-w)^3=(z+w)P'(0)+2P'(1).$$

In fact $P'(0)=(z-w)[a(z+w)-2b]$. At the other end interchange the roles of the two states, replacing the ratio by its reciprocal. The resulting derivative in the reversed variable is $b/z^2-2a/z+a$; multiplying the difference by $-z^2w^2$ gives $P'(1)=(z-w)[b(z+w)-2azw]$. Substitution proves the identity, including $z=w$. Writing $P(t)=t(1-t)(A+Bt)$ gives an evaluation without differentiation: set $Y_1=9P(1/3)/2$, $Y_2=9P(2/3)/2$. Then $P'(0)=2Y_1-Y_2$ and $P'(1)=Y_1-2Y_2$. Two fitting roots make $P$ zero at both interior points; hence $a(z-w)^3=0$. This proves uniqueness even at degenerate moment data.

The recovered values on all unit vectors give the quadratic form of the normalized operator by homogeneity, hence its sesquilinear form by complex polarization. For an explicit finite design take an arbitrary orthonormal basis $e_j$, plus $(e_j+e_k)/\sqrt2$ and $(e_j+i e_k)/\sqrt2$ for $j<k$. There are $d+2\binom d2=d^2$ vectors. Write $H=T/\operatorname{tr}(\sigma T)$, $H_{jk}=\langle e_j,He_k\rangle$ (linear in the second entry). The probes at $e_j$ give $H_{jj}$; subtract the half sum of the two diagonals from the next two vector means to obtain $\operatorname{Re} H_{jk}$ and $-\operatorname{Im} H_{jk}$, respectively. This determines $H$ and makes no assertion that the number of mixed readings is optimal.

For stability use $z,w$ equal to the mean ratios for $T,S$ at the same $x$. Both belong to $[K^{-1},K]$ since all individual means lie between the spectral extrema of their respective operators. Write $a',b'$ for the two endpoint readings of $S$, within $\epsilon$ of $a,b$. In the polynomial $P$ use $a,b$ in both numerators as above. At each interior sampling time the term comparing the **actual** two readings after multiplication by $D_z^2 D_w^2$ is bounded by $K^4\epsilon$. The remaining term, due to replacing $a',b'$ in $N_w$, is at most $D_z^2[(1-t)+tw^2]\epsilon\le K^4\epsilon$. Thus $|P(1/3)|,|P(2/3)|\le2K^4\epsilon$. Either endpoint derivative is bounded by $(27/2)$ times the maximum of these two values. The cubic identity, $z+w\le2K$ and $a\ge1$ give $|z-w|^3\le54(K+1)K^4\epsilon$. Take the supremum over unit $x$; the difference of the two normalized operators is self-adjoint, so this supremum of absolute quadratic forms equals its norm by the spectral theorem.

To prove sharpness choose $J=\operatorname{diag}(1,-1)$ in dimension two, $\sigma=I/2$, and $T_\pm=I\pm hJ$ for $0<h<1/2$. Both reference means equal one, their norm difference is $2h$, and their condition numbers $(1+h)/(1-h)$ tend to one. For *every* state let $v=\operatorname{tr}(\rho J)\in[-1,1]$. Since $J^2=I$, the difference of readings in absolute value is

$$\left|\frac{h^2(1-v^2)}{(1+hv)^2}-\frac{h^2(1-v^2)}{(1-hv)^2}\right|=\frac{4h^3|v|(1-v^2)}{(1-h^2v^2)^2}.$$

This is uniformly $O(h^3)$, and it is of order $h^3$ at $v=1/2$. A higher exponent would bound $2h$ by $o(h)$. Even an arbitrarily fixed two-dimensional reference can be used: diagonalize it and take $J$ to exchange its two eigenbasis vectors instead. Then $J^2=I$ and $\operatorname{tr}(\sigma J)=0$ as required. For $K=1$ every positive operator in the class is scalar and the normalized error vanishes.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): for a known lag $h>0$ and a semibounded-below self-adjoint generator $A$, the heat step $T=e^{-hA}$ is bounded, positive and injective even if zero is in its spectrum. From its recovered normalization $H=T/\operatorname{tr}(\sigma T)$ form $A_0=-h^{-1}\log H$ by measurable spectral calculus. If $E_H$ denotes the spectral resolution of $H$, this means

$$D(A_0)=\{x:\int_{(0,\|H\|]}|\log\lambda|^2\,d\langle x,E_H(\lambda)x\rangle<\infty\}.$$

Injectivity gives $E_H(\{0\})=0$; no logarithm at an atom zero is needed. In the spectral representation of $A$ the eigenvalue variable $s$ is mapped to $e^{-hs}/\operatorname{tr}(\sigma T)$, so $A_0=A+h^{-1}\log(\operatorname{tr}(\sigma T))I$ on exactly $D(A)$. Adding a finite constant to the spectral variable does not change square integrability against the finite vector measure. Conversely every $A_0+cI$, $c\in\mathbb R$, is semibounded below with this domain, and its heat step is $e^{-hc}H$, giving the same measurements. The domain and generator modulo an energy shift are therefore identified even when the conditioning hypothesis for stability fails.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for expectation and variance in a pure state; §2.2, (2.16)–(2.17), printed p. 67, for quadratic forms and complex polarization; §3.1, (3.26) and Theorem 3.2, printed pp. 103–104, for the domain and action of a spectral multiplier. The reference-mixture identification, scalar inversion, finite design, sharp stability exponent and heat-generator application are deductions here.
