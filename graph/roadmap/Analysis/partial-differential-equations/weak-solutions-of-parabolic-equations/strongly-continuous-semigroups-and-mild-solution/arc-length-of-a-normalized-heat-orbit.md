# Arc length of a normalized heat orbit

Let $A$ be a lower-semibounded self-adjoint operator on a complex Hilbert space, $v$ a unit vector, and $u(t)=e^{-tA}v/\|e^{-tA}v\|$ for $t>0$. Let $b$ be the bottom of the support of the **state's** spectral measure, not necessarily the bottom of $\sigma(A)$. In energy coordinates $x=\lambda-b$, denote the state law by $\mu$ on $[0,\infty)$, and set

$$p=\mu(\{0\}),\qquad m_k=\mu([2^k,2^{k+1})),\quad k\in\mathbb Z.$$

Write $\ell(I)=\int_I\|u'(t)\|dt$ for the arc length on a time interval, allowing infinity, and $\ell=\ell((0,\infty))$. This measures the path of the unit vector in the Hilbert norm, not just the distance between its endpoints. Then

$$\ell<\infty\quad\Longleftrightarrow\quad p>0\ \text{ and }\ \sum_{k\in\mathbb Z}\sqrt{m_k}<\infty.$$

More precisely, the initial portion $0<t<1$ has finite length if and only if $\sum_{k\ge0}\sqrt{m_k}<\infty$, even without a bottom atom. The portion $t>1$ has finite length if and only if $p>0$ and $\sum_{k<0}\sqrt{m_k}<\infty$. If $p>0$ the following dimension-free bounds hold, including at infinity:

$$\tfrac12 e^{-2}\sqrt p\sum_k\sqrt{m_k}\ \le\ \ell\ \le\ \frac{2}{\sqrt p}\sum_k\sqrt{m_k}.$$

For each fixed $0<p<1$ the exact range of total lengths is the extended interval $[\arccos\sqrt p,\infty]$, **even with spectrum in $[0,1]$**. The minimum holds exactly when the state has just one excited energy (all of $1-p$ at one $x>0$). Each finite value occurs in finite dimension, and infinite length can occur despite norm convergence to the ground component. If $p=1$, the orbit is constant and has length zero.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the state law is the scalar spectral measure at $v$, translated by its own spectral bottom. In terms of the projection-valued resolution it is $\mu(J)=\|P_A(b+J)v\|^2$, also for unbounded $A$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative $u'(t)$ of the Hilbert-space-valued curve.
- [Length of a $C^1$ curve](../../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md): on each compact subinterval $\int\|u'\|\,dt$ is the length of the curve; on an open interval $\ell$ is the limit over increasing compact subintervals.

## Proof depends on

- [Heat evolution for a nonpositive self-adjoint operator](../../parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/spectral-heat-evolution.md): Use the linked heat semigroup on the reducing space $P_A([b,\infty))H$, which contains $v$. There $bI-A$ is nonpositive, even when $A$ has spectrum below $b$ on the full space. The factor $e^{-tb}$ cancels in the normalization, so we may use the spectral multipliers at $x=\lambda-b\ge0$. Put $Z(t)=\int e^{-2tx}d\mu(x)>0$. The normalized vector corresponds to $e^{-tx}/\sqrt{Z(t)}$. It converges in norm to $v$ as $t\downarrow0$: apply the [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md) to $|e^{-tx}-1|^2\le1$ along any sequence tending to zero, then normalize. For positive $t$ its norm derivative exists, since $x^j e^{-t x}$ is bounded for each fixed $j$ locally uniformly away from zero time. With $\mu_t(dx)=e^{-2tx}d\mu(x)/Z(t)$ this gives

$$\|u'(t)\|^2=\operatorname{Var}_{\mu_t}(x)=\frac{1}{2Z(t)^2}\iint(x-y)^2e^{-2t(x+y)}d\mu(x)d\mu(y).$$

No first or second moment of the initial state is needed. If $p>0$ the orbit converges in norm at infinity to the normalized bottom projection $g=P_A(\{b\})v/\sqrt p$, again by dominated convergence. If $p=0$, for each $\delta>0$ the squared norm fraction at $x\ge\delta$ is at most $e^{-t\delta}/\mu([0,\delta/2])$, which tends to zero since zero is the support infimum. A norm limit would therefore be supported at shifted energy zero; in the closed cyclic space of $v$ this subspace is zero when $p=0$. No norm limit is possible for the unit vectors. Finite length after time one would make them Cauchy, a contradiction.
First assume $p>0$. In the nonnegative double integral keep only pairs with one member the bottom atom and the other in shell $k$, in both orders. Since $Z(t)\le1$, the speed on $I_k=[2^{-k-1},2^{-k}]$ is at least $\sqrt{p m_k}\,2^k e^{-2}$: throughout this time band $tx\le2$ for $x$ in the shell. The bands are disjoint except at endpoints, giving the lower bound after integration. For the upper estimate, the second moment bounds the variance and $Z(t)\ge p$, so

$$\|u'(t)\|\le p^{-1/2}\sum_k 2^{k+1}e^{-t2^k}\sqrt{m_k}.$$

This follows by bounding each shell's squared contribution to the unnormalized second moment and using the sum of square roots to bound the square root of the sum. The atom contributes zero. Integrate the nonnegative terms to obtain the asserted upper bound. On $t>1$ the high-shell terms $k\ge0$ have integrals bounded by $2p^{-1/2}e^{-2^k}\sqrt{m_k}$, which always sum. For $k<0$ every lower-bound band lies in $[1,\infty)$. This proves the late-time test, including the no-atom case above.

For initial time replace $p$ in the upper speed estimate by $Z(1)>0$, since $0<t<1$. The low shells have integrals bounded by $Z(1)^{-1/2}2^{k+1}\sqrt{m_k}$, always summable there. For a lower bound not using $p$, choose $M>0$ with $q=\mu([0,M])>0$. For shells with $2^k>2M$ and $k\ge0$, pair a point $x$ in the shell with $y\in[0,M]$. Then $x-y\ge2^{k-1}$, $e^{-tx}\ge e^{-2}$ on $I_k$ and $e^{-ty}\ge e^{-M}$. Both orders of these disjoint pairs contribute, giving at least $2^{k-1}e^{-2-M}\sqrt{q m_k}$ in speed there. Integration over the initial-time bands proves necessity for the high-energy series; deleting finitely many shells does not affect finiteness. This proves both separate criteria.

**Minimum and all lengths above it.** For $0<p<1$ write $u(t)=\cos\theta(t)\,g+\sin\theta(t)\,w(t)$, where $w(t)$ is the unit normalization of the excited part and $\cos\theta(t)=\sqrt{p/Z(t)}$. This is a real positive angle decomposition inside the Hilbert sphere. The angle decreases from $\arccos\sqrt p$ to zero because $Z(t)$ decreases to $p$. Since $w(t)\perp g$ and $\operatorname{Re}\langle w,w'\rangle=0$, the squared speed is $|\theta'|^2+\sin^2\theta\,\|w'\|^2$. This proves the geometric lower bound. Equality forces $w'=0$ for every positive time by continuity and $\sin\theta>0$. The same variance calculation on the conditional excited spectral law then gives zero variance, equivalent to all excited mass lying at a single energy since the exponential tilt is strictly positive everywhere. Conversely that case traverses precisely the two-level arc at fixed $w$ and attains the minimum.

To reach an arbitrary finite larger target, split the excited mass evenly among $N$ distinct energies $4^{-j}$, $1\le j\le N$. These lie in distinct shells and the lower bound grows like $\sqrt{N(1-p)}$ at fixed $p$. In the same finite diagonal space, move each level continuously from $1$ to $4^{-j}$ along its line segment, keeping all state weights fixed. Length is continuous in this parameter: speed is a continuous finite-sum expression for each $t>0$ and is bounded by $p^{-1/2}e^{-4^{-N}t}$ since every excited energy stays in $[4^{-N},1]$. Dominated convergence applies even at the initially repeated energy. The intermediate value theorem thus realizes each finite length between the minimum and the chosen endpoint. Finally put total mass $1-p$ at the energies $4^{-j}$, $j\ge1$, with weights proportional to $j^{-2}$. The diagonal operator on a countable Hilbert space with an additional zero eigenvector has spectrum in $[0,1]$ and these are the state weights for a unit vector with coordinates their square roots (bottom coordinate $\sqrt p$). The dyadic square-root sum diverges, yet the vector tends in norm to $g$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for expectation and variance in a unit state; §3.1, (3.26) and Theorem 3.2, printed pp. 103–104, for the spectral multiplier domain and the scalar norm and expectation identities. The dyadic arc-length tests and bounds, exact range at fixed bottom mass, and equality and realization arguments are deductions here.
