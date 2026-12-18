# Optimal decay prefactors for pulsed circle transport

Fix an attenuation factor $0<r<1$ and an arc $I=[0,\delta)$ of length $0<\delta<1$ on $\mathbb T=\mathbb R/\mathbb Z$. With normalized arclength, consider the sampled propagation operator on $L^2(\mathbb T)$

$$ (Tf)(x)=r^{\mathbf1_I(x)} f(x+\alpha). $$

Thus the profile undergoes constant-speed transport between unit-time samples and is multiplied by $r$ on the gate at the end of each step. The shift is written for the **profile**, not for the forward trajectory. The origin of the gate is immaterial by translation. Set $N_0=0$ and $N_n(x)=\sum_{j=0}^{n-1}\mathbf1_I(x+j\alpha)$, $m_n=\operatorname*{ess\,inf}_x N_n(x)$. The norm is $\|T^n\|=r^{m_n}$.

For irrational $\alpha$, the limiting log norm per step is $\delta\log r$. But a finite prefactor at that very exponent,

$$ C_*:=\sup_{n\ge0}r^{-n\delta}\|T^n\|<\infty, $$

exists **exactly when** $\delta=k\alpha\pmod 1$ for an integer $k$. In the other cases the normalized norms are unbounded along a subsequence, though each strictly slower exponential decay rate has a uniform bound.

In the finite case the integer $k$ is unique and nonzero. Put $s=\operatorname{sgn}k$ and take the integer index set $J=\{1,\ldots,k\}$ for $k>0$, or $J=\{k+1,\ldots,0\}$ for $k<0$. With fractional part $\{u\}=u-\lfloor u\rfloor$, define

$$ H(x)=s\sum_{j\in J}\{x-j\alpha\},\qquad H_l=s\sum_{j\in J}\{(l-j)\alpha\}\quad(l\in J). $$

The exact least prefactor and a bounded, invertible conjugating multiplier are

$$ C_*=r^{-B},\qquad B=1+\max_{l\in J}H_l-\min_{l\in J}H_l,\qquad T=r^\delta M_{r^H}R_\alpha M_{r^H}^{-1}, $$

where $R_\alpha f(x)=f(x+\alpha)$ and $M_w f=wf$. The condition number of this multiplier is $C_*$; in particular no bounded similarity to this constant-attenuation rotation can have smaller condition number.

For rational $\alpha=p/q$ in lowest terms ($q=1$ allowed), set $a=\lfloor q\delta\rfloor/q$. The log norm per step tends to $a\log r$ and the exact least prefactor at that rate is

$$ \sup_{n\ge0} r^{-na}\|T^n\|=r^{-\max_{0\le j<q}(ja-m_j)}. $$

Each $m_j$ in this formula is a finite endpoint computation. Uniform exponential decay holds precisely when $q\delta\ge1$. Below threshold there are nonzero profiles with no norm loss at any step. These statements are for the norm rather than its square.

## Depends on

- [Multiplication operator on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): each pulse is multiplication by a bounded positive two-valued function. Free transport over one sample translates the profile, an isometry with inverse $R_{-\alpha}$ since circle arclength is invariant. Endpoint conventions on the gate do not affect these operators on $L^2$.

## Proof depends on

- [Norm of an L² multiplication operator with measurable multiplier](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): by induction, $T^n=M_{r^{N_n}}R_{n\alpha}$. Its norm is the essential supremum of the multiplier, namely $r^{m_n}$, since translation is onto and $0<r<1$. This norm calculation can also be tested on normalized indicators of sets on which the multiplier approaches its essential supremum. The count is constant on the open gaps between the finitely many endpoints $-j\alpha$ and $\delta-j\alpha$ modulo one, $0\le j<n$. Thus the smallest count on these positive-length gaps is $m_n$; one may ignore coincident endpoints and evaluate the count at a midpoint of every gap.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../harmonic-analysis/fourier-series/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md): for irrational $\alpha$, averages of a continuous test along the first $n$ iterates converge to its arclength integral **uniformly in the initial phase**. For the character of nonzero order $h$ this is the geometric sum divided by $n$, bounded in modulus by $2/(n|1-e^{2\pi i h\alpha}|)$ independently of $x$. Constants are unchanged, and uniform trigonometric approximation gives the result for continuous tests. Continuous lower and upper tests for $\mathbf1_I$ can be chosen equal to it outside arbitrarily small neighborhoods of the two endpoints, tapering linearly there and bounding it at the endpoints themselves. Their integrals approach $\delta$, proving $N_n/n\to\delta$ uniformly and hence the log norm limit. For any $0<\gamma<-\delta\log r$, the limit bounds $e^{\gamma n}\|T^n\|$ eventually; the finitely many remaining values are finite. This argument alone does not bound the prefactor at the limiting exponent.
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): write $g=\mathbf1_I-\delta$, $S_ng=N_n-n\delta$, and let $R$ denote $x\mapsto x+\alpha$ on points. Finiteness of the critical prefactor is precisely a **one-sided** lower bound on $S_n g$ uniform in $n$ for almost every $x$. One common invariant conull set suffices by taking countably many intersections, over $n$ and integer translates. On that set put $h(x)=\inf_{n\ge0}S_ng(x)$; the empty sum is zero so $h$ is bounded on both sides and measurable. From $S_{n+1}g(x)=g(x)+S_ng(Rx)$ we get $h(x)\le g(x)+h(Rx)$. The nonnegative difference on the right has integral zero because $\int g=0$ and $R$ preserves measure. Thus $h-h\circ R=g$ almost everywhere, giving a bounded transfer from the one-sided hypothesis. In particular the function $v=e^{2\pi i h}$ satisfies $v\circ R=e^{2\pi i\delta}v$, since $\mathbf1_I$ is integer valued. The unit-modulus function $v\in L^2$ has a nonzero Fourier coefficient by completeness. For such an index $k$, translation multiplies the coefficient by $e^{2\pi i k\alpha}$, giving $\delta=k\alpha\pmod1$. This necessity used neither an everywhere bound nor a two-sided orbit discrepancy assumption. When the congruence fails the supremum is infinite, and since each particular norm ratio is finite, there is a subsequence of increasing indices on which it tends to infinity.
- [Weyl's equidistribution criterion](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md): for the converse use $\mathbf1_I(x)-\delta=\{x-\delta\}-\{x\}$. When $\delta=k\alpha\pmod1$, subtracting $H(x+\alpha)$ from $H(x)$ telescopes to that expression for either sign of $k$. Hence $S_ng=H-H\circ R^n$ and the conjugacy in the statement follows. Its condition number is $r^{-\operatorname{ess\,osc}H}$, where the essential oscillation is the essential supremum minus essential infimum. This is an upper bound for all normalized powers.

It is sharp. For each $\epsilon>0$ there are open intervals $U,V$ where $H$ is within $\epsilon$ of its essential minimum and maximum respectively, since it is piecewise affine with finitely many jumps. Some positive iterate $R^n$ maps part of $U$ into $V$ with an overlap of positive length: the difference set $V-U$ is open, and the positive orbit $n\alpha$ is dense (also follows from the character sums above). On that overlap $H(R^n x)-H(x)$ comes within $2\epsilon$ of the essential oscillation. Thus $\sup_n(n\delta-m_n)=\operatorname{ess\,osc}H$. Any similarity to $r^\delta R_\alpha$ bounds the normalized powers by its condition number, proving optimality. The breakpoints $l\alpha$, $l\in J$, are distinct. Between them $H$ has slope $k\ne0$, so the essential extrema are obtained from the one-sided limits there. The right limit is $H_l$ and the left limit is $H_l+s$ since just one fractional part jumps from one to zero. Taking the maximum and minimum of these two finite lists gives exactly $B$ above.

For rational shift the $q$ phases in a full orbit form a translate of the $1/q$ lattice. Its number in $I$ is $\lfloor q\delta\rfloor$ or $\lceil q\delta\rceil$: lift and count integers in a half-open interval of length $q\delta$. If these numbers differ, each occurs on positive measure since the average count is $q\delta$; when they agree the count is constant. Write $n=kq+j$, $0\le j<q$. As $R^q$ is the identity, $N_n(x)=kN_q(x)+N_j(x)$, so $m_n\ge k\lfloor q\delta\rfloor+m_j$. For $n=kq$ there is equality. The exponent limit also follows for all residues since on a positive-measure minimal full-cycle set the remaining count is at most $q-1$. The supremum of $na-m_n$ is at most $\max_{j<q}(ja-m_j)$, attained by an index in that very finite list. This proves the rational formula. When $q\delta<1$ the set $\{N_q=0\}$ has positive measure and is invariant under $R$; profiles supported there have no loss. When $q\delta\ge1$ the rate is strictly negative and the finite prefactor gives uniform decay. For the excluded trivial gate lengths zero or one the multiplier is constant and the least prefactor is one at its exact rate.

## Related topics

- [Kesten's theorem on intervals of bounded remainder](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/bounded-remainder-sets/bounded-remainder-interval-length-holds.md): this result concerns a two-sided discrepancy bound for a specified orbit. The one-sided essential lower bound governing the operator prefactor above was proved directly.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.2, (2.1.4)–(2.1.5), printed p. 28, for translation of initial data by the constant-speed transport equation between pulses. The pulse model, the exact-power bounds, the one-sided discrepancy criterion and conjugacy, and both least-prefactor formulas are deductions here.
