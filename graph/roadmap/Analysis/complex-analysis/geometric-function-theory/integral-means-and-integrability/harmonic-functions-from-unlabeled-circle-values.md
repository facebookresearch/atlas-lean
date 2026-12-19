# Harmonic functions from unlabeled circle values

Let $u$ be real harmonic on the open unit disc with $\nabla u(0)\ne0$. For each measured $0<r<1$ the record is the probability law of $u(re^{i\Theta})$ when $\Theta$ is uniform on the circle. Radii are labeled; no angle labels, not even correspondences between points on different circles, are known. Exact laws at a set of radii accumulating at zero or at a point of $(0,1)$ determine $u$ up to **one common rotation or reflection of the argument**. These symmetries always preserve the record. The result uses no injectivity, boundedness on the whole disc, or boundary values at radius one.

For real harmonic polynomials of degree at most $n\ge1$ with the same noncritical-center hypothesis, it suffices to know the ordinary angular moments of orders $1,\ldots,n+1$, rather than the full laws. One may measure all these moments at any $\lfloor n(n+1)/2\rfloor$ distinct positive radii below one. This radius count is sufficient, not asserted necessary. The highest moment order **is sharp**: even at every radius the first $n$ moments need not determine a degree-$n$ polynomial up to those symmetries.

## Depends on

- [Harmonic conjugate](../../../potential-theory/harmonic-functions-in-the-plane/harmonic-conjugate.md): a harmonic conjugate provides the imaginary part of the holomorphic lift. We recover the real harmonic function, not an arbitrary additive imaginary constant or a choice of orienting angle.

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../../potential-theory/exists-differentiable-on-re-eq-of-harmon.md): the disc is simply connected, so write $u(z)=c+\operatorname{Re} f(z)$ with $c=u(0)$ and the unique holomorphic $f(z)=\sum_{k\ge1}a_k z^k$ satisfying $f(0)=0$. Indeed two lifts of the same real part differ by a purely imaginary constant. The angular mean on every interior circle is $c$, by averaging the power series. Thus the data give $c$ and all their centered moments. The Cauchy–Riemann equations give $a_1=u_x(0)-i u_y(0)\ne0$. Choose a rotation making $a_1$ real positive. Reflection across the real axis then conjugates all the $a_k$ at once. These changes preserve the angular laws because they preserve uniform measure at every radius.
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): for real $t$ let $P_k(t)=[z^k]\exp(tf(z))$, with $P_0=1$. On each interior circle Parseval applied to this exponential gives the integral-mean identity

$$\mathbb E\exp\!\big(2t(u(re^{i\Theta})-c)\big)=\sum_{k\ge0}|P_k(t)|^2 r^{2k}.$$

The left side is an observable because the circle values have a compact range. In fact each $P_k$ is a polynomial of degree at most $k$: for $k\ge1$ its coefficient of $t^l$ is $[z^k]f^l/l!$ for $1\le l\le k$. Write $s=r^2$ and let $B_m(s)=2^m\mathbb E[(u(re^{i\Theta})-c)^m]/m!$. Each $B_m$ extends to a power series on $|s|<1$ and

$$[s^k]B_m(s)=[t^m]\big(P_k(t)\overline{P_k(\bar t)}\big).$$

To justify this coefficient extraction, on any $|z|=\rho<1$ the exponential is uniformly bounded for complex $t$ in any fixed compact disc. Cauchy's coefficient estimate bounds $|P_k(t)|$ by a constant times $\rho^{-k}$ there. The product series with $\overline{P_k(\bar t)}$ thus converges normally for $|s|<\rho^2$ locally uniformly in $t$. Its Taylor coefficients agree with those obtained from the real integral identity by differentiation in $t$. Taking $\rho$ arbitrarily close to one proves the extension. Consequently each measured moment curve is uniquely specified by its values at the assumed radii, by the identity theorem, including when their accumulation point is zero. In what follows write $|P_k(t)|^2$ as shorthand for this polynomial on the real $t$ axis.

**Recursive recovery.** At $k=1$, the coefficient of $t^2$ gives $|a_1|^2$, fixing $a_1$ after the chosen rotation. For $k\ge2$ split $P_k(t)=t a_k+Q_k(t)$. The polynomial $Q_k$ begins in degree two and is entirely known from $a_1,\ldots,a_{k-1}$ because a degree-$k$ term in $f^l$ with $l\ge2$ cannot use $a_k$. The residual after subtracting $|Q_k(t)|^2$ is

$$|a_k|^2t^2+2t\operatorname{Re}\!\left(a_k\overline{Q_k(t)}\right).$$

Its degree-two coefficient gives $|a_k|^2$. Its degree-$(k+1)$ coefficient gives $2(a_1^k/k!)\operatorname{Re}a_k$, since the coefficient of $t^k$ in $Q_k$ is $a_1^k/k!$. Thus the real part and absolute imaginary part are known. For as long as the coefficients found are real this requires no choice. At the first nonreal coefficient, say $a_j$, choose positive imaginary part by the single allowed reflection. If there is never such an index, all coefficients are already determined.

For each later $k>j$, take $l=k-j+1\ge2$. In $[z^k]f^l$ there are $k-l=j-1$ extra powers of $z$ beyond choosing only the linear term in every factor. Hence a term involving $a_j$ must choose it exactly once and all other factors must contribute $a_1$; no higher index can occur. Every other contribution uses only real coefficients of index below $j$. It follows that

$$\operatorname{Im}([t^l]Q_k)=\frac{a_1^{l-1}}{(l-1)!}\operatorname{Im}a_j\ne0.$$

The residual's degree-$(l+1)$ coefficient now gives $2\operatorname{Re}(a_k\overline{[t^l]Q_k})$. With $\operatorname{Re}a_k$ known this fixes the signed $\operatorname{Im}a_k$. Induction recovers the whole Taylor series of the normalized lift. Any two functions producing the observations have the same nonzero $|a_1|$ and, after these common-coordinate conventions, agree everywhere by their Taylor series. In particular independent angular rearrangements at individual radii give no additional harmonic partners.

**Polynomial data.** For a harmonic polynomial of degree at most $n$, the normalized lift has degree at most $n$ (its derivative $u_x-i u_y$ is a holomorphic polynomial of degree at most $n-1$). The recursion needs only indices $k\le n$. At each such index it reads the coefficients of $t^2,t^{k+1}$ and, when required, $t^{l+1}$ with $l<k$. All are available from centered moments of orders through $n+1$; higher coefficients of $|P_k|^2$ need not be measured. To see the finite-radius claim, expand $(\operatorname{Re}f)^m$ in analytic and conjugate monomials on a circle. A term surviving angular averaging has the same total positive and negative Fourier indices. Its power of $r$ is therefore even and at most $mn$. It follows that $B_m$ has degree at most $\lfloor mn/2\rfloor$ in $s$. For $m\ge1$ it vanishes at $s=0$ after centering. The measured first moment gives $c$; after centering, interpolation using the given distinct squared radii and this known zero supplies every required $B_m$ for $m\le n+1$.

**Failure one order earlier.** For $n\ge2$ take $u_\phi(z)=\operatorname{Re}(z+\epsilon e^{i\phi}z^n)$ with $\epsilon>0$. The linear term is normalized, so the phases $\phi=0$ and $\phi=\pi/2$ are not related by rotation or reflection: only identity and conjugation preserve that linear term. In a moment of order $m$, a surviving monomial with unequal counts of the $+n$ and $-n$ modes has a nonzero imbalance $j$ in those counts. Canceling its angular frequency requires at least $n|j|$ linear factors in addition to at least $|j|$ factors of frequency magnitude $n$. Thus no such term occurs for $m\le n$; all surviving terms cancel the coefficient phase. The two functions have identical first $n$ moments at every radius. At degree one the mean alone plainly cannot distinguish two different positive slopes. This proves sharpness without claiming uniqueness for arbitrary harmonic functions with critical center.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=236), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.1), (6.4.3)–(6.4.10), printed pp. 226–227, for the polar harmonic equation, separated angular modes and regular disc expansion; §1.4.3, Example 1.4.7, (1.4.14)–(1.4.15), printed p. 19, for Cauchy–Riemann and harmonicity of the components. The identification from unlabeled values, coefficient recursion, sharp moment order and finite radius count are deductions here.
