# Saddle structure of correlated equilibria in the one-population moment model

**Model.** $M$ neural populations with effective weights $w_{ij}$, decay rates $\alpha_i>0$, inputs $I_i$ and smooth gain functions $f_i$. The **infinite-size model** for the mean activities $\nu_i$ and the correlations $\Delta_{ij}$ is:

$$
\begin{aligned}
\dot\nu_i&=-\alpha_i\nu_i+f_i(s_i)+\tfrac12 f_i''(s_i)\sum_{k,l}w_{ik}w_{il}\Delta_{kl},\qquad s_i=\sum_j w_{ij}\nu_j+I_i,\\
\dot\Delta_{ij}&=-(\alpha_i+\alpha_j)\Delta_{ij}+\sum_k\big[f_i'(s_i)w_{ik}\Delta_{kj}+f_j'(s_j)w_{jk}\Delta_{ki}\big].
\end{aligned}
$$

With $\Delta\equiv0$ the mean equation is the Wilson–Cowan (WC) system $\dot\nu_i=-\alpha_i\nu_i+f_i(s_i)$.

For one population ($M=1$) the infinite-size model is planar:

$$
\dot\nu=-\alpha\nu+f(s)+\tfrac12 f''(s)w^2\Delta,\qquad \dot\Delta=2\big(-\alpha+wf'(s)\big)\Delta,\qquad s=w\nu+I .
$$

A state is **acceptable** if $\nu\ge0$ and $\Delta\ge0$ (correlations are limits of variances).

**Theorem (Touboul–Ermentrout, Theorem 2).** The one-population infinite-size model has no acceptable asymptotically stable fixed point with $\Delta>0$; in particular none is exponentially stable. Precisely, a fixed point with $\Delta\ne0$ requires $wf'(s^*)=\alpha$ at $s^*=w\nu^*+I$; if $f''(s^*)\ne0$ it is unique on that line,

$$
\Delta^*=\frac{2\big(\alpha\nu^*-f(s^*)\big)}{w^2f''(s^*)},
$$

and its Jacobian

$$
\begin{pmatrix}\tfrac12 f^{(3)}(s^*)w^3\Delta^* & \tfrac12 f''(s^*)w^2\\ 2f''(s^*)w^2\Delta^* & 0\end{pmatrix}
$$

has determinant $-f''(s^*)^2w^4\Delta^*<0$ whenever $\Delta^*>0$, so the fixed point is a saddle; if $f''(s^*)=0$ and also $\alpha\nu^*=f(s^*)$, there is a line of non-hyperbolic fixed points with a zero eigenvalue, while if $f''(s^*)=0$ and $\alpha\nu^*\ne f(s^*)$ there is no fixed point with $\Delta\ne0$.

**Consequence.** Assume $f''(s^*)\ne0$ at every $s^*$ with $wf'(s^*)=\alpha$. Then there is no nonconstant acceptable periodic solution of positive period, and hence no acceptable limit cycle.

## Remarks

**The source's claims beyond the statement above.** J. D. Touboul and G. B. Ermentrout, arXiv:1008.2839v2, with sections and theorem as numbered there. Section 1.3: "both Bressloff (4) and BCC (6) models converge to the same equations". Section 2.2.1, Theorem 2: "In the one population infinite size system, there does not exist any acceptable stable fixed point with strictly positive correlation $\Delta$." This claim does not hold when stable means Lyapunov stable and $f''(s^*) = 0$; see the description for a counterexample. In the proof of Theorem 2: "the function $f$ is assumed to be sigmoidal"; and, for the degenerate case: "In a very particular case (for precisely tuned values of the parameters), one can hence have $f''(w\nu^*+I) = 0$." and "This fixed point is never exponentially stable, since in that case the Jacobian matrix has a zero eigenvalue". After the proof: "We can now easily conclude that there are no acceptable cycles." and "In conclusion, there are no acceptable limit cycles and all acceptable fixed points are saddles. Thus, the only stable behavior are the uncorrelated stationary states of the scalar WC equation." This claim does not hold when $f''(s^*) = 0$; see the description for a counterexample.

## Sources

- Jonathan D. Touboul and G. Bard Ermentrout, "Finite-size and correlation-induced effects in mean-field dynamics", *Journal of Computational Neuroscience* 31 (2011), 453–484, <https://doi.org/10.1007/s10827-011-0320-5>. Preprint version: arXiv:1008.2839 (2010), <https://doi.org/10.48550/arXiv.1008.2839>.
