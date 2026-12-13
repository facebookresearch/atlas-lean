# Quadratic interpolation on a spectral Hilbert scale

Let $B$ be a possibly unbounded self-adjoint operator on a complex Hilbert space $H$ with spectrum contained in $[1,\infty)$. Give $D(B)$ the norm $\|v\|_1=\|Bv\|$. For $x\in H$, write $\mu_x(E)=\langle x,P_B(E)x\rangle$ for its scalar spectral measure and define the quadratic decomposition cost by

$$
 K_2(t,x)^2=\inf_{v\in D(B)}\left(\|x-v\|^2+t^2\|Bv\|^2\right),\qquad t>0.
$$

The unique minimizer is $v_t=(I+t^2B^2)^{-1}x$, and the minimum is

$$
 K_2(t,x)^2=\int_{[1,\infty)}\frac{t^2\lambda^2}{1+t^2\lambda^2}\,d\mu_x(\lambda).
$$

For $0<\theta<1$ the following identity holds in $[0,\infty]$:

$$
 \int_0^\infty t^{-2\theta} K_2(t,x)^2\,\frac{dt}{t}
 =\frac{\pi}{2\sin(\pi\theta)}\int_{[1,\infty)}\lambda^{2\theta}\,d\mu_x(\lambda).
$$

Thus the quadratic real interpolation norm is finite exactly on $D(B^\theta)$, where it is $\sqrt{\pi/(2\sin(\pi\theta))}\,\|B^\theta x\|$. This exact factor is for the quadratic cost, not the sum of norms in the ordinary $K$-functional. Moreover, knowing $K_2(t_j,x)$ at **any** sequence of positive scales $t_j\to\infty$ determines $\mu_x$ uniquely, including its total mass. This is a statement of exact determination of the measure, not of the vector or of stable numerical recovery.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): the spectral bound gives $\|v\|\le\|Bv\|$ on $D(B)$, so $\|Bv\|$ is equivalent to the graph norm, but is the particular endpoint norm used in the formulas. Since the graph of the self-adjoint $B$ is closed in $H\oplus H$, its graph norm is complete. Hence $D(B)$ is a Hilbert space continuously included in $H$.
- [Complex interpolation of Banach couples](complex-interpolation/main.md): a compatible Banach couple has both endpoints embedded in a common Hausdorff vector space, here $H$. We use real interpolation by decomposing $x=(x-v)+v$, not the complex strip method. If $K(t,x)=\inf_v(\|x-v\|+t\|Bv\|)$, the scalar inequalities $\sqrt{a^2+b^2}\le a+b\le\sqrt2\sqrt{a^2+b^2}$ for $a,b\ge0$ give $K_2\le K\le\sqrt2 K_2$.
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/projection-valued-measures.md): $\mu_x$ is a positive measure supported on $[1,\infty)$ with total mass $\|x\|^2$. In particular it remains finite when $x$ is not in the domain of $B$.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): apply the spectral multiplier $(1+t^2\lambda^2)^{-1}$ to $x$. Its product with $\lambda^2$ is bounded for fixed $t>0$, so $v_t\in D(B^2)$ and $x-v_t=t^2 B^2v_t$. For any $v=v_t+w$ with $w\in D(B)$, expansion of the cost about $v_t$ adds exactly $\|w\|^2+t^2\|Bw\|^2$. The real cross terms cancel because $\langle Bv_t,Bw\rangle=\langle B^2v_t,w\rangle$. Thus the infimum is attained there, and equality forces $w=0$.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): in the minimum the two squared norms have multipliers $(t^2\lambda^2)^2/(1+t^2\lambda^2)^2$ and $t^2\lambda^2/(1+t^2\lambda^2)^2$ against $\mu_x$. Adding yields the asserted formula. The same spectral domain and norm rule says $x\in D(B^\theta)$ exactly when $\int\lambda^{2\theta}d\mu_x<\infty$, in which case the integral equals $\|B^\theta x\|^2$.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): by Tonelli interchange the nonnegative scale and spectral integrals, without assuming finiteness of the result. At fixed $\lambda\ge1$ substitute $u=t\lambda$: the inner scale integral is $\lambda^{2\theta}\int_0^\infty u^{1-2\theta}/(1+u^2)\,du$. The integral converges at zero because $\theta<1$, and at infinity because $\theta>0$.
- [Residue theorem for a simple closed curve](../../complex-analysis/cauchy-theory/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): with $u=e^{y/2}$ and $a=1-\theta$, the scalar integral is half the integral of $e^{ay}/(1+e^y)$ on the real line. Integrate $e^{az}/(1+e^z)$ around $[-R,R]+i[0,2\pi]$ counterclockwise. The top contributes $-e^{2\pi ia}$ times the bottom; the vertical sides vanish as $R\to\infty$ by the bounds $2\pi e^{-aR}/(1-e^{-R})$ and $2\pi e^{aR}/(e^R-1)$. The only pole inside is $i\pi$, with residue $-e^{i\pi a}$. Thus the real integral is $-2\pi i e^{i\pi a}/(1-e^{2\pi ia})=\pi/\sin(\pi a)$. Including the half gives $\pi/(2\sin(\pi\theta))$.
- [Hausdorff moment determinacy on [0, 1]](../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md): send $\mu_x$ to a measure $\nu$ on $[0,1]$ by $q=\lambda^{-2}$. With $z=t^{-2}$, the measured square is $C(z)=\int (1+zq)^{-1}\,d\nu(q)$. Write $m_k=\int q^k\,d\nu$. The finite geometric identity gives, for every $z>0$ and $k\ge0$,

$$
 (-z)^{-k}\left(C(z)-\sum_{l=0}^{k-1}(-z)^l m_l\right)=\int\frac{q^k}{1+zq}\,d\nu(q).
$$

The difference between $m_k$ and the right side is nonnegative and at most $z m_{k+1}\le z m_0$. At $k=0$ the sum is empty, so $m_0=\lim_j C(t_j^{-2})$; then, recursively, the same limit operation on the left gives every $m_k$ from the given samples and the lower moments. Only $t_j^{-2}\to0$ was needed. Two candidates with these data therefore have equal moments on $[0,1]$ and are equal by compact moment determinacy (polynomials are uniformly dense in the continuous tests). The change of variable is a homeomorphism from $[1,\infty)$ onto $(0,1]$, with inverse $q\mapsto q^{-1/2}$ there; the pushforward has no mass at zero. Pulling it back recovers the original scalar spectral measure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the domains and squared norms of spectral multipliers. Evaluating the scalar integral used here is posed as an exercise in Problem 3.36, printed p. 129, with the exponent in that problem taken to be twice the interpolation parameter. The minimizing decomposition, normalized interpolation identity and recovery from a sequence of scales are deductions here.
