# Minimax recovery across a missing time window

Let $T,B\subset\mathbb R$ be bounded Lebesgue measurable sets of positive measure. An unknown signal $f\in H=L^2(\mathbb R;\mathbb C)$ has frequency leakage $\|\mathbf1_{B^c}\widehat f\|_2\le\eta$, with the unitary angular-frequency transform. Only the signal outside $T$ is observed: the data are $y=\mathbf1_{T^c}f+e$, where $e$ vanishes on $T$ and $\|e\|_2\le\delta$. Fix $\eta,\delta>0$. There is no a priori bound on $\|f\|_2$.

Extend functions in $L^2(T)$ by zero and restrict their Fourier transforms to $B$. This operator has an attained largest singular value $c$, with $0<c<1$. Over **all** estimators $\Phi:L^2(T^c)\to H$, linear or not, the optimal worst-case error for reconstructing the whole signal is

$$
 \inf_\Phi\ \sup_{f,e\ \mathrm{admissible}}\|f-\Phi(\mathbf1_{T^c} f+e)\|_2
 =\sqrt{\frac{\eta^2+2c\eta\delta+\delta^2}{1-c^2}}.
$$

An attaining linear estimator is $\Phi(y)=M^{-1}y$, with $y$ extended by zero on $T$. Here $P$ is multiplication by $\mathbf1_T$, $Q=\mathcal F^{-1}\mathbf1_B\mathcal F$ is the band projection, $P^\perp=I-P$, $Q^\perp=I-Q$, and

$$
 a=\frac{\delta(\eta+c\delta)}{\eta(\delta+c\eta)},\qquad M=a Q^\perp+P^\perp.
$$

This is the unique least-squares fit minimizing $a\|Q^\perp u\|^2+\|P^\perp u-y\|^2$ over all $u\in H$.

## Depends on

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): use $\widehat f(\xi)=(2\pi)^{-1/2}\int e^{-ix\xi}f(x)\,dx$ on $L^1\cap L^2$, extended unitarily to $H$. Relative to the convention with phase $-2\pi ixw$, rescaling $\xi=2\pi w$ and multiplying the transform by $(2\pi)^{-1/2}$ preserve Plancherel. Thus $P,Q$ are orthogonal projections, and frequency leakage is exactly $\|Q^\perp f\|$. The exterior data space is identified with $P^\perp H$.

## Proof depends on

- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): write $K:L^2(T)\to L^2(B)$ for the restricted transform. Functions supported on $T$ are integrable by Cauchy–Schwarz against $\mathbf1_T$, so the transform has the indicated integral formula. Its kernel on $B\times T$ has constant modulus $(2\pi)^{-1/2}$. Its Hilbert–Schmidt norm is therefore $\sqrt{|B||T|/(2\pi)}>0$, and $K$ is compact and nonzero. Its operator norm $c$ equals $\|QP\|$, since on $PH$ the $L^2$ norm of $Q u$ is the norm of the restricted transform and $P$ kills $(PH)^\perp$. In particular $c\le1$.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): the compact positive operator $K^*K$ has a unit eigenvector $v\in PH$ for its norm $c^2>0$: in a compact spectral decomposition the nonzero eigenvalues can only accumulate at zero. Under extension by zero, $K^*K$ is $PQP$ restricted to $PH$, by Plancherel. Thus $\|Qv\|=c$. If $c=1$, orthogonal decomposition forces $v=Qv$, giving a nonzero signal supported in $\overline T$ whose transform is supported in $\overline B$. This contradicts simultaneous compact-support uncertainty. In one dimension the contradiction follows directly: the Fourier integral of the compactly supported $v$ has an everywhere convergent power series about any real frequency, by expanding its exponential and dominating the series on bounded frequency disks by a constant times $|v|$. It vanishes almost everywhere on an open ray outside $\overline B$, hence everywhere on the ray by continuity. All Taylor coefficients at an interior point of that ray vanish, so the whole transform, and then $v$, is zero. We conclude $0<c<1$.

Define $w=Qv/c$. It is a unit vector in $QH$, $Pw=cv$, and $\langle v,w\rangle=c$. For $\sigma=\sqrt{1-c^2}$ put $f_0=(\eta v+\delta w)/\sigma$. Then $\|Q^\perp f_0\|=\eta$ and $\|P^\perp f_0\|=\delta$ because $\|Q^\perp v\|=\|P^\perp w\|=\sigma$. Both $f_0$ and $-f_0$ can yield $y=0$, using exterior noise exactly cancelling the exterior signal. By the triangle inequality any answer to these identical data makes an error at least $\|f_0\|$ for one of the two inputs. Its squared norm is precisely the claimed squared radius.
- [Adjoint preserves the operator norm](../../operator-theory/bounded-operators/operators-on-hilbert-space/douglas-factorization-lemma/norm-adjoint.md): for the matching upper bound work in the full signal space, without decomposing all pairs of projections into planes. Define $S:H\to QH\oplus PH$ by $S u=(\sqrt a\,Q u,Pu)$. For $q\in QH$, $p\in PH$, the overlap bound $|\langle p,q\rangle|\le c\|p\|\|q\|$ follows from $|\langle Qp,q\rangle|$ and $\|QP\|=c$. Thus $\|S^*(q,p)\|^2=\|\sqrt a\,q+p\|^2$ is at most the quadratic form of the scalar matrix $\left(\begin{smallmatrix}a&\sqrt a c\\\sqrt a c&1\end{smallmatrix}\right)$ on $(\|q\|,\|p\|)$. Its largest eigenvalue bounds $\|S^*\|^2=\|S\|^2$. Since $M=(a+1)I-S^*S$, we have $M\ge\tau I$, where $\tau$ is the smaller root of $(a-\tau)(1-\tau)=ac^2$. This root is positive as the determinant is $a(1-c^2)>0$. With our chosen $a$, one checks $\tau=\delta(1-c^2)/(\delta+c\eta)$: indeed $a-\tau=c\delta/\eta$ and $1-\tau=ac\eta/\delta$. This proves the bound on all of $H$.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): coercivity gives $\|Mu\|\ge\tau\|u\|$ by Cauchy–Schwarz. The range of $M$ is therefore closed, and its orthogonal complement is the kernel of $M^*=M$, which is zero. Hence $M^{-1}$ exists on $H$ and is bounded. For any exterior datum $y$, set $u_*=M^{-1}y$ and write $J(u)=a\|Q^\perp u\|^2+\|P^\perp u-y\|^2$. Expanding at $u_*$ cancels the cross term because $Mu_*=P^\perp y=y$, giving $J(u)=J(u_*)+\langle M(u-u_*),u-u_*\rangle$. This proves the asserted unique minimizer. For the true signal, $J(f)\le a\eta^2+\delta^2$, while $J(u_*)\ge0$. Hence the squared error is at most $(a\eta^2+\delta^2)/\tau=(\eta^2+2c\eta\delta+\delta^2)/(1-c^2)$, which is the indistinguishable-pair lower bound.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.1, (7.3), printed p. 187, Theorem 7.5 and Lemma 7.6, printed p. 190, for the angular Fourier convention, unitarity and integral realization; Theorem 7.12, printed p. 193, for impossibility of simultaneous compact support. The finite-measure norm comparison used here with exponents $1$ and $2$ is posed as an exercise in Problem 0.36, printed p. 37. The concentration-norm attainment, minimax radius, indistinguishable signals and optimal weighted estimator are deductions here.
