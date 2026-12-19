# Optimal nonnegative potentials for interval Dirichlet levels

Fix $L>0$, $M\ge0$ and an integer $j\ge1$. Let $V\in L^1(0,L)$ be real, nonnegative almost everywhere, with $\int_0^L V=M$. Write $\lambda_j(V)$ for the $j$th eigenvalue, counted **starting at one**, of the Dirichlet problem $-u''+Vu=\lambda u$. Use the form on $H^1_0(0,L)$,

$$
 q_V(w,u)=\int_0^L (\overline{w'}u'+V\overline w u)\,dx.
$$

Thus $\lambda$ is an eigenvalue if a nonzero $u$ in the form domain satisfies $q_V(w,u)=\lambda\langle w,u\rangle_{L^2}$ for every $w$ there. The sharp bound is

$$
 \max_{V\ge0,\ \int V=M}\lambda_j(V)=K^2,\qquad
 K=\frac{j\pi+\sqrt{j^2\pi^2+4LM}}{2L}.
$$

Here are **all** maximizing potentials up to almost-everywhere equality. Choose any $j$ lengths $h_i\ge0$ whose sum is $M/K^2$. In increasing order put

$$
 a_i=\frac{(i-1/2)\pi}{K}+\sum_{r<i} h_r,\qquad
 V(x)=K^2\sum_{i=1}^j\mathbf1_{(a_i,a_i+h_i)}(x).
$$

A zero length contributes no potential. For $j=1$ the single plateau is centered and the maximizer is unique; for $M>0$ and $j>1$ different allocations give different maximizers. For $M=0$ only $V=0$ occurs for any $j$.

There is also an exact deficit identity. Let $k=\sqrt{\lambda_j(V)}$, normalize $u(0)=0$, $u'(0)=1$, and let $\theta$ be the continuous argument of $u'+iku$ with $\theta(0)=0$. Then

$$
 (K-k)\big[L(K+k)-j\pi\big]=\int_0^L V(x)\cos^2\theta(x)\,dx.
$$

## Depends on

- [Prüfer coordinates of a nonzero solution](../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md): the shooting angle is a continuous lift, not a principal argument computed separately at each point. For the unscaled phase we use $u=\rho\sin\phi$, $u^{\prime}=\rho\cos\phi$; the scaled phase replaces $u$ in the state by $ku$. For integrable $V$ we justify the coordinate equations almost everywhere below.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): we use the interval realization of $H^1_0$: absolutely continuous functions vanishing at both endpoints whose derivative is square integrable. Cauchy–Schwarz gives $|u(x)-u(y)|\le\sqrt{|x-y|}\,\|u^{\prime}\|_2$, where $\|u^{\prime}\|_2$ denotes the norm of the derivative. In particular the potential integral is well defined and $\|u^{\prime}\|_2^2\le q_V(u,u)\le(1+LM)\|u^{\prime}\|_2^2$.

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): the derivative norm makes this space complete: taking the derivative identifies it with the closed zero-integral subspace of $L^2$, with inverse integration from zero. Hence the equivalent form norm also makes it a Hilbert space. For $f\in L^2$, Riesz representation gives a unique $Tf$ in the domain with $q_V(w,Tf)=\langle w,f\rangle$; the functional is bounded by $L\|w'\|_2\|f\|_2$. Viewed in $L^2$, $T$ is self-adjoint by the form identity and positive since $\langle Tf,f\rangle=q_V(Tf,Tf)$. It is injective because the form domain contains the dense smooth compactly supported tests. The inclusion from the form domain into $L^2$ is compact: on a grid of mesh $d$, replace each function by its value at the left endpoint of each cell. This finite-rank approximation has $L^2$ error bounded by $\sqrt{Ld}\,\|u'\|_2$. Thus $T$ is compact.
- [Spectral theorem for compact normal operators](../../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): diagonalizing this compact positive injective operator gives strictly positive eigenvalues tending to zero; their reciprocals are exactly the form eigenvalues. A weak eigenfunction has distributional second derivative $(V-\lambda)u\in L^1$, so $u'$ has an absolutely continuous representative (subtract the primitive of that right-hand side to get a distribution with zero derivative). Conversely any Dirichlet solution with absolutely continuous $u,u'$ satisfies the weak equation by integration by parts. The left-normalized solution exists on the closed interval, is real for real $\lambda$, and never has both Cauchy data zero by uniqueness. One can extend $V$ by zero beyond the interval to apply the initial-value theorem with $0$ an interior point. Every Dirichlet eigenfunction is a scalar multiple of this solution, so all levels are simple.
- [Terminal phase at the ordered shooting eigenvalues](../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/terminal-phase-at-ordered-eigenvalues.md): we verify the shooting index for $L^1$ coefficients rather than impose smoothness on the admissible potentials. Write $u_\lambda$ for the left-normalized solution, and lift $\phi_\lambda=\arg(u'_\lambda+i u_\lambda)$ from zero. Its terminal value is continuous in $\lambda$: the states vary uniformly on the interval for nearby parameters (subtract their first-order integral equations and use Gronwall with integrable coefficient $1+V+|\lambda|+1$). The state at a fixed parameter stays a positive distance from the origin, so nearby lifts stay close. For any real increment $s$, subtracting the two shooting equations gives the Wronskian identity

$$
 u'_\lambda(L)u_{\lambda+s}(L)-u_\lambda(L)u'_{\lambda+s}(L)
 =s\int_0^L u_\lambda u_{\lambda+s}\,dx.
$$

Indeed differentiate the left expression in space using the two equations and its zero initial value. Divide by the product of the terminal state radii to obtain the sine of the terminal angle difference. Letting $s\to0$ shows $\partial_\lambda\phi_\lambda(L)=\int_0^L u_\lambda^2\,dx/(u_\lambda'(L)^2+u_\lambda(L)^2)>0$. At $\lambda=0$ the initial slope one and $u''=Vu$ imply $u>0$, $u'\ge1$ to the right of zero: until a first positive zero the derivative cannot decrease, so no such zero is possible. Thus $0<\phi_0(L)<\pi/2$.
- [Differential equations for the Prüfer phase and radius](../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/phase-and-radius-differential-equations.md): for each $k>0$, use $u=u_{k^2}$ and $\theta=\arg(u'+iku)$. This lift is absolutely continuous: on the compact interval the state stays away from zero and finitely many local smooth angle charts suffice. Differentiating at almost every point gives

$$
 \theta'=\frac{k(u'^2-u u'')}{u'^2+k^2u^2}=k-\frac{V}{k}\sin^2\theta.
$$

In particular $\theta(L)\ge kL-M/k$. The unscaled and scaled state vectors have positive dot product $u'^2+ku^2$, hence their lifts, initially equal, differ by less than $\pi/2$. It follows that $\phi_{k^2}(L)\to+\infty$ as $k\to\infty$. Since the Dirichlet levels are positive and occur precisely where the increasing terminal angle is a multiple of $\pi$, the $j$th has $\phi_{k^2}(L)=j\pi$. There the two terminal angles are multiples of $\pi$ differing by less than $\pi/2$, so $\theta(L)=j\pi$ also.

Integrating the scaled equation therefore gives $Lk^2-j\pi k=\int V\sin^2\theta$. Subtract this from $LK^2-j\pi K=M$ to get the deficit identity. Its bracket is positive since $kL\ge j\pi$ and $K>0$. This proves the upper bound and shows that equality requires and suffices that $V\cos^2\theta=0$ almost everywhere.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): suppose equality holds. Away from the levels $\pi/2+\pi\mathbb Z$ we have $V=0$ and $\theta'=K$ almost everywhere. On those levels $\theta'=0$ almost everywhere: on each level set, at every nonisolated point where the derivative exists one can take a sequence of other points of the same value, forcing the derivative to vanish. The isolated points of one level set are countable and there are countably many levels in question. The phase equation then gives $V=K^2$ almost everywhere on those sets. Absolute continuity and nonnegativity of the resulting derivative make $\theta$ nondecreasing, even though monotonicity in space was not assumed for a general $V$. Each intermediate level $(i-1/2)\pi$ is therefore attained on one closed interval, possibly a singleton. Between these intervals the phase advances with slope $K$, so the first and last free segments have length $\pi/(2K)$ and the complete intervening free segments length $\pi/K$. The interval lengths give exactly the stated $h_i$, including zero lengths, and their total mass is $M$ after multiplication by $K^2$.
- [Gronwall inequality in integral form](../../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): conversely, for a stated allocation construct the phase which increases linearly with slope $K$ on the free pieces and stays at $(i-1/2)\pi$ on the $i$th plateau. Their total length is $j\pi/K+M/K^2=L$, so the terminal angle is $j\pi$. This phase solves the scaled integral equation at $k=K$. It is the actual phase: the absolute difference of two solutions with the same initial angle is at most $\int_0^x (V/K)|\theta_1-\theta_2|$, because $\sin^2$ is $1$-Lipschitz. The integrating-factor Gronwall argument gives zero even for this $L^1$ coefficient: the integral bound $F$ starts at zero and satisfies $F'\le(V/K)F$, so $F\exp(-\int_0^x V/K)$ is nonincreasing. Thus the terminal angle certifies precisely the $j$th level. Uniqueness of that lifted phase also makes its plateau lengths recoverable from any maximizer, including when some are zero. This proves the asserted classification.

## Sources

- Derived here, using Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, Theorem 9.1, printed pp. 218–219, for solvability and spectral-parameter dependence of the Sturm–Liouville initial-value problem. The form realization, the phase-deficit identity, the sharp fixed-mass bound at each Dirichlet level and the classification of all maximizing potentials are derived here; Teschl states none of them.
