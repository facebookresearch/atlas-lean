# Recovering diffusivity with a rotating circle thermometer

Consider heat flow $u_t=\kappa u_{xx}$ on the circle of circumference $2\pi$. Both the diffusivity $\kappa>0$ and the initial temperature $f\in L^2(dx/(2\pi))$ are unknown. The time step $h>0$, initial sensor angle $x_0$ and rotation step $\theta$ are known. Observe the entire exact sequence of scalar samples

$$
 y_j=u(jh,x_0+j\theta),\qquad j=1,2,\ldots.
$$

If $\theta/(2\pi)$ is irrational, **every nonconstant record determines both $\kappa$ and $f$**, with $f$ determined up to almost-everywhere equality. A constant record determines the matching constant initial temperature but gives no information about $\kappa$. The result works for complex data and in particular for real initial temperatures and real measurements.

If $\theta/(2\pi)=p/q$ in lowest terms ($q\ge1$), joint identification fails even among real single-frequency profiles producing nonconstant records. At fixed known diffusivity the precise information in the record is as follows. Write $a_n$ for the Fourier coefficients of $f$ and $A_n=e^{inx_0}a_n$. The mean $a_0$ is always visible. For each $n>0$ with $q\nmid 2n$, both $A_n$ and $A_{-n}$ are visible separately. When $q\mid 2n$, only $A_n+A_{-n}$ is visible. These are the only losses at fixed diffusivity. Even in the irrational case with diffusivity known, inversion from the sample supremum norm to the initial $L^2$ norm is not continuous at the zero record.

## Depends on

- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): under probability arclength $f=\sum_{n\in\mathbb Z}a_ne^{inx}$ in $L^2$ and $\|f\|_2^2=\sum_n|a_n|^2$. Each periodic mode acquires the heat factor $e^{-\kappa n^2 t}$; this follows by differentiating the mode and solving the scalar coefficient equation. The resulting series tends to $f$ in $L^2$ as $t\downarrow0$ by the square-summable tail bound. No point value of the initial $L^2$ function is used.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for every $t_0>0$, Cauchy–Schwarz bounds $\sum |a_n|(1+|n|)^m e^{-\kappa n^2 t_0}$ for any fixed $m$. Hence the series and its derivatives converge uniformly for $t\ge t_0$, defining the classical heat solution there. In particular let $\lambda_n=e^{-\kappa h n^2}e^{in\theta}$. We have $y_j=\sum_n A_n\lambda_n^j$, with $\sum_n|A_n\lambda_n|<\infty$. The samples are bounded and $y_j\to a_0$ as $j\to\infty$, since the nonconstant modes decay uniformly in the sum.

The sequence gives the analytic germ at zero

$$
 G(z)=\sum_{j\ge1}y_j z^{j-1}=\sum_{n\in\mathbb Z}\frac{A_n\lambda_n}{1-\lambda_n z}\qquad(|z|<1).
$$

The geometric series may be exchanged there: absolute convergence follows from $\sum|A_n\lambda_n|/(1-|z|)<\infty$. Starting at the first *positive* time is what supplies this summable numerator.
- [Locally uniform limits of holomorphic functions are holomorphic](../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): the right side continues meromorphically to the plane. The possible poles $1/\lambda_n$ have no finite accumulation point because their moduli are $e^{\kappa h n^2}$. On every compact set avoiding them, all but finitely many denominators have modulus at least $1/2$, so the tail converges uniformly by the same summable majorant. At any possible pole the finitely many terms with that pole have total residue $-\sum_{n:\,1/\lambda_n=z}A_n$; the remaining sum is holomorphic in a neighborhood. A zero sum therefore makes the point removable. The germ uniquely determines the actual poles and their residues even if $\kappa$ is not known: for two proposed continuations, delete both locally finite candidate pole sets. The remaining plane is connected, since bounded paths may be detoured around finitely many points. Equality on the original disk propagates by the holomorphic identity principle, so principal parts agree at each deleted point.

In the irrational case $e^{-in\theta}$ is distinct for every signed integer $n$. Thus the argument of each actual pole labels its integer frequency without knowing the damping. For a nonconstant mode there is no other summand at its pole to cancel it; a pole $z$ labeled by $n\ne0$ gives $\kappa=\log|z|/(hn^2)$. Each nonzero coefficient is obtained as $a_n=-e^{-inx_0}\operatorname{Res}_{z=1/\lambda_n}G$; assigning residue zero at a removable point gives the absent coefficients as well. A constant record $y_j=c$ has germ $c/(1-z)$, also when $c=0$, so no nonconstant frequency can be present. Conversely $f=c$ gives that record for every positive $\kappa$.
- [Observability of discrete-time linear systems over a finite horizon](observability-rank-condition-discrete-time.md): on a finite set of modes, samples are repeated observations of a diagonal time-step map with eigenvalues $\lambda_n$. For the full $L^2$ problem the pole computation, rather than a finite-horizon rank test, proves the same grouping rule even with infinitely many occupied modes. At fixed $\kappa$, coincident moduli require equal absolute frequencies; for $n>0$ the two phases coincide exactly when $e^{2in\theta}=1$, or $q\mid 2n$ in the rational case. The residues then give precisely the stated sums. Conversely those sums determine the record term by term and any redistribution within a combined pair that keeps its sum unchanged is invisible. For real data the amplitudes at opposite frequencies are conjugate, so the combined sum is just twice the real part.

For an explicit ambiguity with unknown diffusivity, take an integer $n>0$, $m=n+q$, initial profiles $\cos(n(x-x_0))$ and $\cos(m(x-x_0))$, with diffusivities $\kappa$ and $\kappa n^2/m^2$ respectively. Their sampled angular cosines agree at every step, while the damping factors agree by construction. The record is nonconstant: it tends to zero but is positive at every positive multiple of $q$. Finally, for any rotation step and fixed $\kappa$, $f_N=\sqrt2\cos(N(x-x_0))$ has $\|f_N\|_2=1$ whereas $\sup_{j\ge1}|y_j|\le\sqrt2 e^{-\kappa hN^2}\to0$. In the injective irrational case this proves discontinuity of the inverse on its range, not just the absence of a particular reconstruction algorithm.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22) and Remark 4.5.1(b), printed p. 162, for complex Fourier modes, orthogonality, Parseval and the periodic two-dimensional eigenspaces; §6.1.1, (6.1.4)–(6.1.5), printed p. 209, for the decay factor of a separated heat mode. The moving observation, joint recovery from poles and residues, constant exception, rational aliases and instability are deductions here.
