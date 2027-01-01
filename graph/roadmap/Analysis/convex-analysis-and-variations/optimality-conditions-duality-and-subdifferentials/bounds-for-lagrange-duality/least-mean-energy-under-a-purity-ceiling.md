# Least mean energy under a purity ceiling

Let $H$ be a lower-semibounded self-adjoint operator on a separable infinite-dimensional complex Hilbert space. Write $a=\inf\sigma(H)$ and $e=\inf\sigma_{\rm ess}(H)$, where the essential spectrum $\sigma_{\rm ess}(H)$ is the spectrum with its isolated eigenvalues of finite multiplicity removed, taking $e=+\infty$ for empty essential spectrum. Fix $0<p\le1$. Minimize the mean energy $\mathcal E(\Gamma)$ over positive trace-class operators $\Gamma$ with $\operatorname{tr}\Gamma=1$ and **purity** $\operatorname{tr}\Gamma^2\le p$. The state need not commute with $H$. Mean energy is the spectral integral, allowed to be $+\infty$, against the probability $J\mapsto\operatorname{tr}(\Gamma P_H(J))$.

For a real cutoff $s$ put $F_s=(sI-H)_+$. Whenever $F_s$ is Hilbert–Schmidt there is a lower bound

$$\mathcal E(\Gamma)\ge s-\sqrt p\,\|F_s\|_2.$$

The following cases determine the exact value $E_p$, attainment, and the role of this bound.

**Ground-space regime.** A state has energy $a$ exactly when it is supported on $\ker(H-aI)$. If this space has dimension $g>0$, such a state satisfies the purity ceiling for some choice of state exactly when $p\ge1/g$ (use $1/\infty=0$). In that case $E_p=a$ and the minimizing states are precisely the feasible states supported there. If $e=a$, then $E_p=a$ for **every** $p$, whether or not a feasible state exists on the ground space. If none exists there, the infimum is not attained. No unique Hilbert–Schmidt limit of all minimizing sequences is asserted when the bottom is essential.

**Discrete bottom and active ceiling.** Suppose $a<e$. Now $g$ is finite and positive; the ground-space rule covers $p\ge1/g$. For $p<1/g$ define, at $a<s<e$,

$$q(s)=\frac{\operatorname{tr} F_s^2}{(\operatorname{tr}F_s)^2},\qquad p_c=\lim_{s\uparrow e}q(s).$$

If $e=+\infty$, or $e<\infty$ and $\operatorname{tr}F_e=\infty$, then $p_c=0$. Otherwise $p_c=\operatorname{tr}F_e^2/(\operatorname{tr}F_e)^2>0$. For $p_c<p<1/g$, there is a unique $s\in(a,e)$ with $q(s)=p$. The sole minimizing state and its energy are

$$\Gamma_* = F_s/\operatorname{tr}F_s,\qquad E_p=s-\sqrt p\,\|F_s\|_2.$$

**Essential-edge regime.** For $0<p\le p_c$ with $p<1/g$, the edge is finite and $F_e$ is nonzero and trace class. In this case

$$E_p=e-\sqrt p\,\|F_e\|_2,\qquad G=\frac{\sqrt p}{\|F_e\|_2}F_e,\qquad \operatorname{tr}G=\sqrt{p/p_c}.$$

At equality $p=p_c$ the unique minimizer is $G$. Below $p_c$ no state attains the infimum, even if $e$ itself is an eigenvalue. Every minimizing sequence converges to $G$ in Hilbert–Schmidt norm: exactly $1-\sqrt{p/p_c}$ of the trace is absent from the limit. More precisely, this is the mass not seen by exhausting the Hilbert space with finite-rank projections *after* taking the sequence limit. It is not a loss of normalization of the individual states.

## Depends on

- [Trace-class operators on an arbitrary Hilbert space](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md): positive trace-class operators of trace one (states), their trace and $\operatorname{tr}\Gamma^2$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral measure $P_H$, spectral integrals of the unbounded operator $H$, and the functional calculus defining $F_s=(sI-H)_+$.
- [Hilbert–Schmidt operator on ℓ²](../../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md): the Hilbert–Schmidt norm, computed from matrix entries in an orthonormal basis.
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/mem-essential-spectrum-tfae.md): the essential spectrum and its bottom $e$ (that page is stated for bounded operators).

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): splitting the mean energy at a cutoff and finite-rank spectral truncations.
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/mem-essential-spectrum-tfae.md): spectral windows about a point of the essential spectrum.

## Expansion

A good expansion links:

- The essential spectrum of a possibly unbounded self-adjoint operator (convention as in Teschl, §4.4, printed pp. 140–141): a real point lies in it exactly when every open interval about it has an infinite-dimensional spectral projection, so compact intervals below $e$ have finite-dimensional spectral projections.
- Hilbert–Schmidt operators on an arbitrary separable Hilbert space: the inner product $\operatorname{tr}(A^*B)$, its Cauchy–Schwarz inequality, and $\|\Gamma\|_2^2=\operatorname{tr}\Gamma^2$ for a self-adjoint trace-class $\Gamma$.
- The identity $\operatorname{tr}(\Gamma f(H))=\int f\,d\operatorname{tr}(\Gamma P_H)$ for a state $\Gamma$ and a bounded nonnegative Borel function $f$.
- The spectral decomposition of a positive compact operator as $\sum_i\gamma_i|\varphi_i\rangle\langle\varphi_i|$ with orthonormal $\varphi_i$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=152), AMS Graduate Studies in Mathematics 157 (2014), §4.4, printed pp. 140–141, for the eigenvalue list below the essential spectrum and its edge convention; §6.3, Lemma 6.15, (6.28), printed pp. 167–168, for the basis-independent trace of a trace-class operator. The main result is derived here.
