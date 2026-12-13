# Positive-density observations of a forced unitary evolution detect the generator range

Let $A:D(A)\subseteq H\to H$ be self-adjoint on a complex Hilbert space. For a constant forcing vector $x\in H$, let

$$
 u(t)=\int_0^t e^{-i(t-r)A}x\,dr,\qquad t\ge0,
$$

be the zero-initial-data mild solution of $u'=-iAu+x$. Let $T_k\to\infty$ and take arbitrary Lebesgue measurable sets $E_k\subseteq[0,T_k]$ of positive length with $|E_k|/T_k\to\delta\in(0,1]$. Write $J_k=|E_k|^{-1}\int_{E_k}\|u(t)\|^2dt$. Then $\liminf_k J_k<\infty$ if and only if $x\in\operatorname{Ran} A$ (the actual range, not its closure). Outside the range $J_k\to+\infty$.

When $x\in\operatorname{Ran} A$, write $y$ for the unique solution of $Ay=x$ orthogonal to $\ker A$. It is the preimage of least norm. With $L_\delta=2(1-\sin(\pi\delta)/(\pi\delta))$ and $U_\delta=2(1+\sin(\pi\delta)/(\pi\delta))$, one has

$$
 L_\delta\|y\|^2\le\liminf_k J_k\le\limsup_k J_k\le U_\delta\|y\|^2.
$$

Both factors are sharp for each $\delta$, already with a single nonzero spectral frequency. In particular at density one the sampled mean converges to $2\|y\|^2$. The sets of times need not be intervals, nested, or chosen independently of the observed response.

## Depends on

- [The Duhamel integrand is integrable](interval-integrable-duhamel-integrand.md): the group $U(t)=e^{-itA}$ is strongly continuous and unitary, so on the real Banach space underlying $H$ the Duhamel integrand for this constant input is continuous and Bochner integrable on every finite interval.
- [The Duhamel term is continuous](continuous-duhamel.md): $u$ is continuous. Substitution gives $u(t)=\int_0^t U(s)x\,ds$. The measured quantity is the mean of the squared norm of this primitive, not the squared norm of a time-averaged orbit.
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md): write $P$ for the spectral resolution of $A$, and $\mu(S)=\|P(S)x\|^2$ for the scalar spectral measure of the forcing. The zero-frequency mass is $\|P(\{0\})x\|^2$, which must be distinguished from mass close to zero.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): by spectral calculus the range criterion is $\mu(\{0\})=0$ and $D=\int_{\lambda\ne0}\lambda^{-2}\,d\mu(\lambda)<\infty$. Indeed if $x=Av$, its spectral measure off zero is $\lambda^2d\mu_v$ and the atom at zero vanishes. Conversely under these two conditions use the multiplier $1/\lambda$ off zero, set to zero at zero, on $x$. Its value $y$ satisfies $\|y\|^2=D$, lies in $D(A)$ since $\int\lambda^2\,d\mu_y\le\|x\|^2$, and has $Ay=x$. Since all other preimages differ by a kernel vector and $P(\{0\})y=0$, this $y$ is exactly the minimum-norm preimage.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): the multiplier for $u(t)$ is $b_t(0)=t$ and $b_t(\lambda)=(1-e^{-it\lambda})/(i\lambda)$ off zero. At fixed $t$, the scalar Riemann sums for the continuous orbit integral converge pointwise to this multiplier and are all bounded by $t$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the squared difference of a Riemann multiplier and $b_t$ is at most $4t^2$. Dominated convergence against the finite measure $\mu$, followed by the squared spectral norm formula, shows that the operator Riemann sums on $x$ converge to $b_t(A)x$. The same sums converge in norm to $u(t)$ by continuity of the orbit. Hence even when $x\notin D(A)$ we have $\|u(t)\|^2=t^2\mu(\{0\})+\int_{\lambda\ne0}(2-2\cos(t\lambda))\lambda^{-2}d\mu(\lambda)$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): set $g_\lambda(t)=2-2\cos(\lambda t)$ and $a_k(\lambda)=|E_k|^{-1}\int_{E_k}g_\lambda(t)dt$. The integrands are measurable and nonnegative, so Tonelli gives the nonzero-frequency contribution to $J_k$ as $\int_{\lambda\ne0} a_k(\lambda)\lambda^{-2}d\mu$. The zero-frequency contribution is at least $\mu(\{0\})|E_k|^2/3$: for $m=|E_k|$, replacing $[0,m]\setminus E_k$ by $E_k\setminus[0,m]$ replaces times by larger ones on equal lengths, so $\int_{E_k}t^2dt\ge\int_0^m t^2dt$. Thus a nonzero kernel component forces divergence.

For fixed $\lambda\ne0$, the selected scalar mean has $\liminf a_k(\lambda)\ge L_\delta$ and $\limsup a_k(\lambda)\le U_\delta$. Here are the thresholds giving these constants. Put $g(\theta)=2-2\cos\theta$ and average phases on $[-\pi,\pi]$ with probability length measure. For the lower bound choose $a=2-2\cos(\pi\delta)$. For any selection, $\int_{E_k}g_\lambda\ge a|E_k|-\int_0^{T_k}(a-g_\lambda)_+dt$. The mean of the last integrand on $[0,T_k]$ tends to the period mean of $(a-g)_+$: the bounded remainder after complete periods has length at most $2\pi/|\lambda|$. Now $g\le a$ exactly on the central arc $|\theta|\le\pi\delta$ up to endpoints, whose normalized length is $\delta$. Dividing by $|E_k|$ shows the lower limit is at least the average of $g$ on this arc, namely $2-2\sin(\pi\delta)/(\pi\delta)$. For the upper bound take $a=2+2\cos(\pi\delta)$ and use $\int_{E_k}g_\lambda\le a|E_k|+\int_0^{T_k}(g_\lambda-a)_+dt$. The arc where $g\ge a$ is centered at $\pi$ modulo $2\pi$ and also has normalized length $\delta$. The same calculation bounds the upper limit by its average $2+2\sin(\pi\delta)/(\pi\delta)$. These arguments include $\delta=1$ and require period averaging only at a fixed nonzero $\lambda$, not uniformly near zero.
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): $L_\delta>0$ since $\sin v<v$ for $v=\pi\delta>0$. Fatou’s lemma on the nonzero frequencies therefore yields $\liminf J_k\ge L_\delta D$, including when $D=\infty$. Together with the zero-frequency estimate this rules out a finite liminf for every $x$ outside the range. For $x$ in the range we have $D=\|y\|^2<\infty$ and $0\le a_k\le4$. Applying Fatou to $(4-a_k)\lambda^{-2}$ and subtracting from the finite number $4D$ gives $\limsup J_k\le U_\delta D$. This proves both sides of the criterion. For sharpness take $H=\mathbb C$, $A=1$, $x=1$ and $T_k=2\pi k$. Choose $E_k$ to retain the central arc of relative length $\delta$ in each period. Its measured mean is exactly $L_\delta$ for every $k$. Retaining instead the equal-length arc centered at $\pi$ gives exactly $U_\delta$. In both cases the minimum preimage has norm one, so neither universal bound can be improved.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i), printed p. 145, for strong continuity and unitarity of the spectral group. The selected-time range criterion for the constantly forced solution, the zero-mode estimate and both sharp density factors are deductions here.
