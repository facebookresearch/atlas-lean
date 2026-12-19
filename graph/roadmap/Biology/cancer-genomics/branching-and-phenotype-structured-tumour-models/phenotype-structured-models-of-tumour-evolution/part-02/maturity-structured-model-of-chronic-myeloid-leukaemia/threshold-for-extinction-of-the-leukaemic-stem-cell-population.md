# Threshold for extinction of the leukaemic stem cell population

An overview of Doumic-Jauffret, Kim and Perthame's threshold for the reduced PDE model of leukaemic stem cells, and of the pages that state its parts. This page states no result of its own: every statement named below is on the page it links, all of them in [Phenotype-structured models of tumour evolution, part 2](../README.md).

## The model

This is a reduced PDE version of the Roeder–Loeffler agent-based model of haematopoiesis in chronic myeloid leukaemia. $A(t)$ is the number of quiescent, fully immature stem cells, and $\Omega(x,t)$ the density of proliferating cells at maturity level $x \in [0,1]$; cells lose stemness as $x$ increases. The [model](../model-5.md) carries the maturation speed $\rho_d > 0$, the net division rate $b > 0$, the rate $\alpha(x,A)$ at which proliferating cells of maturity $x$ return to quiescence when there are $A$ quiescent cells, and the activation rate $\omega(y)$ of quiescent cells when the total proliferating population is $y$; on $x \in [0,1]$ and $A, y \ge 0$ both feedback functions are continuous, positive, strictly decreasing (in $A$ for $\alpha$) and tend to zero.

A [nonnegative solution](../is-solution-5.md) is a continuous pair $(A,\Omega)$ with, for $t > 0$,

$$\frac{dA}{dt} = -\omega(\Omega_{\rm tot})A + \int_0^1\alpha(x,A)\,\Omega(x,t)\,dx,\qquad \partial_t\Omega + \rho_d\,\partial_x\Omega = \big(b - \alpha(x,A)\big)\Omega,$$

$$\Omega(0,t) = \frac{\omega(\Omega_{\rm tot})}{\rho_d}A(t),\qquad \Omega_{\rm tot}(t) = \int_0^1\Omega(x,t)\,dx,$$

the transport equation read as the derivative of $\Omega$ along the characteristic direction $(\rho_d, 1)$. A [steady state](../is-steady-state.md) is a time-independent one, and [steady states are exactly the time-independent nonnegative solutions](../is-solution-const-iff.md).

The threshold quantity is the [reproduction number](../reproduction-number.md) $\mathcal{R} = \mathcal{R}(0)$, the value at $A = 0$ of the [reproduction integral](../reproduction-integral.md)

$$\mathcal{R}(A) = \frac{1}{\rho_d}\int_0^1 \alpha(x,A)\exp\Big(\frac{1}{\rho_d}\int_0^x\big(b - \alpha(s,A)\big)\,ds\Big)dx,$$

which is a reproduction number for the cycle quiescence → activation → maturation → return to quiescence, with the feedbacks at their zero-population values. The integral is [continuous in $A$](../continuous-on-reproduction-integral.md) and [tends to $0$ as $A \to \infty$](../tendsto-reproduction-integral-at-top.md).

## Steady states

Doumic-Jauffret, Kim and Perthame prove (Proposition 5.2) that [zero is always a steady state](../is-steady-state-zero.md), that [a nonzero steady state exists exactly when $\mathcal{R} > 1$](../exists-nonzero-steady-state-iff.md), that [two nonzero steady states agree](../nonzero-steady-state-unique.md), and that [a nonzero steady state $(A,\Omega)$ has $A > 0$, $\Omega > 0$ on $[0,1]$ and $\mathcal{R}(A) = 1$](../pos-of-nonzero.md); [these four facts together](../steady-state-threshold.md) are the threshold for steady states.

## The linearized eigenvalue problem

Freezing the feedbacks at a state gives a return rate $\alpha$ depending on maturity alone and a constant activation rate $\omega > 0$. The [eigenvalue problem](../is-eigen-solution.md) asks, for the source's equations (5.8)–(5.10) without the normalization, that $\Omega$ be continuous on $[0,1]$ with $\rho_d\Omega' = (b - \alpha(x) - \lambda)\Omega$ on $(0,1)$, $\int_0^1\alpha\Omega = (\lambda + \omega)A$ and $\Omega(0) = (\omega/\rho_d)A$; [every solution is the explicit eigenvector](../eq-eigenvector.md) $\Omega(x) = (\omega/\rho_d)A\exp\big(\frac{1}{\rho_d}\int_0^x(b - \alpha(s) - \lambda)\,ds\big)$. The [characteristic function](../char-fun.md) $f(\lambda) = \rho_d(\lambda/\omega + 1) - \int_0^1\alpha(x)\exp\big(\frac{1}{\rho_d}\int_0^x(b - \alpha(s) - \lambda)\,ds\big)dx$ is [continuous](../continuous-char-fun.md) and [strictly increasing](../strict-mono-char-fun.md) and so [has exactly one root](../exists-unique-char-fun-eq-zero.md), which is [positive](../char-fun-root-pos-iff.md), respectively [negative](../char-fun-root-neg-iff.md), under an explicit condition on the data; the [real eigenvalues are exactly its roots](../exists-eigen-solution-iff.md), at a root there is a [normalized positive solution](../exists-pos-eigen-solution.md), and [normalized solutions are unique](../eigen-solution-unique.md).

Together (Proposition 5.3) this is the [linearization](../linearization-eigenvalue.md): for $\rho_d > 0$, a constant $\omega > 0$ and $\alpha$ continuous and positive on $[0,1]$, the problem has a unique real eigenvalue $\lambda$, the root of that equation, with a solution normalized by $\int_0^1\Omega = 1$, $\Omega > 0$ on $[0,1]$ and $A > 0$; and $\lambda > 0$ exactly when $\int_0^1\alpha(x)\exp\big(\frac{1}{\rho_d}\int_0^x(b - \alpha(s))\,ds\big)dx > \rho_d$, the source's (5.12). At the zero state, where $\alpha(x) := \alpha(x,0)$ and $\omega := \omega(0)$, [that eigenvalue is positive exactly when $\mathcal{R} > 1$](../zero-eigenvalue-pos-iff.md) (Propositions 5.3 and 5.5).

## Extinction and instability

Doumic-Jauffret, Kim and Perthame prove (Proposition 5.5) that if $\mathcal{R} \le 1$ then [the zero steady state is globally attractive](../zero-globally-attractive-of-reproduction.md): [every nonnegative solution has $A(t) \to 0$ and $\int_0^1\Omega(x,t)\,dx \to 0$](../zero-globally-attractive.md) as $t \to \infty$; and that if $\mathcal{R} > 1$ then [the zero steady state is unstable](../not-zero-stable-of-one-lt-reproduction-n.md), that is, not [Lyapunov stable](../zero-stable.md) among nonnegative solutions for the total population $A(t) + \int_0^1\Omega(x,t)\,dx$. Since a nonzero steady state exists exactly when $\mathcal{R} > 1$, the zero state is stable exactly when it is the only steady state.

For a return rate independent of maturity, $\alpha(x,0) = a$ for all $x \in [0,1]$, the threshold has a closed form: [$\mathcal{R} > 1$ exactly when $a > b^*$](../one-lt-reproduction-number-iff-of-const.md) (Propositions 5.1 and 5.2), where the [conjugate rate](../conjugate-rate.md) $b^*$ is the [second root](../conjugate-rate-spec.md) of $b\,e^{-b/\rho_d} = b^*e^{-b^*/\rho_d}$, [unique](../conjugate-rate-unique.md) and [equal to $b$ exactly in the degenerate case](../conjugate-rate-self.md); the same comparison [in the integral form](../lt-integral-const-iff.md) (Proposition 5.3) is what the eigenvalue condition becomes.

## Remarks

The source's claims beyond the statements above. The proof of Proposition 5.5 uses a bound on $\partial\alpha/\partial A$, which the model above does not assume, since it does not require $\alpha$ to be differentiable in $A$; the page linked for instability records this. The source also relates the model to Mackey-type delay models of chronic myeloid leukaemia: when $\alpha$ is independent of $x$, the method of characteristics turns the PDE into a delay system with delay $1/\rho_d$, whose characteristic equation coincides with the eigenvalue relation above. No page states that correspondence.

## Sources

- M. Doumic-Jauffret, P. S. Kim and B. Perthame, "Stability Analysis of a Simplified Yet Complete Model for Chronic Myelegenous Leukemia", arXiv:0909.0637 (2009), Section 3 (Approximations 3 and 4, equations (3.10)–(3.12)) and Propositions 5.1, 5.2, 5.3 and 5.5 with its following Remark, <https://doi.org/10.48550/arXiv.0909.0637>.
