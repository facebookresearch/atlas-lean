# Saddle structure of correlated equilibria in the one-population moment model

**Model.** $M$ neural populations with Markovian (quiescent/active) firing, effective weights $w_{ij}$, decay rates $\alpha_i>0$, inputs $I_i$ and smooth sigmoidal gain functions $f_i$. Truncating the moment hierarchy of the master equation at second order (Bressloff's system-size expansion, or the Buice–Cowan normal-ordered cumulant expansion) and letting the population sizes $N_i\to\infty$ in the rescaled variables, both closures converge to the **infinite-size model** for the mean activities $\nu_i$ and the correlations $\Delta_{ij}$:

$$
\begin{aligned}
\dot\nu_i&=-\alpha_i\nu_i+f_i(s_i)+\tfrac12 f_i''(s_i)\sum_{k,l}w_{ik}w_{il}\Delta_{kl},\qquad s_i=\sum_j w_{ij}\nu_j+I_i,\\
\dot\Delta_{ij}&=-(\alpha_i+\alpha_j)\Delta_{ij}+\sum_k\big[f_i'(s_i)w_{ik}\Delta_{kj}+f_j'(s_j)w_{jk}\Delta_{ki}\big].
\end{aligned}
$$

With $\Delta\equiv0$ the mean equation is the Wilson–Cowan (WC) system $\dot\nu_i=-\alpha_i\nu_i+f_i(s_i)$. For finite $N_i$ the Bressloff closure adds the source $\frac{1}{N_i}[\alpha_i\nu_i+f_i(s_i)]\delta_{ij}$ to the correlation equation (the Buice–Cowan closure adds terms of order $1/N_j$ proportional to $f_i'(s_i)w_{ij}\nu_j$), which unfolds the degenerate bifurcations of the infinite-size model.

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

## Remarks

**The source's version.** J. D. Touboul and G. B. Ermentrout, arXiv:1008.2839v2, Section 2.2.1, Theorem 2: "In the one population infinite size system, there does not exist any acceptable stable fixed point with strictly positive correlation $\Delta$." This claim does not hold when stable means Lyapunov stable and $f''(s^*) = 0$; see the description for a counterexample. In the proof of Theorem 2, for the degenerate case: "In a very particular case (for precisely tuned values of the parameters), one can hence have $f''(w\nu^*+I) = 0$." and "This fixed point is never exponentially stable, since in that case the Jacobian matrix has a zero eigenvalue".

**The source's claims beyond the statement above.** Section 2.2.1, after the proof of Theorem 2: "In conclusion, there are no acceptable limit cycles and all acceptable fixed points are saddles. Thus, the only stable behavior are the uncorrelated stationary states of the scalar WC equation." This claim does not hold when $f''(s^*) = 0$; see the description for a counterexample.

## Depends on

- [Stability of uncorrelated Wilson–Cowan solutions in the infinite-size moment model](stability-of-uncorrelated-wilson-cowan-solutions-in-the-infinite-size-moment-model.md)

## Sources

- Jonathan D. Touboul and G. Bard Ermentrout, "Finite-size and correlation-induced effects in mean-field dynamics", *Journal of Computational Neuroscience* 31 (2011), 453–484, <https://doi.org/10.1007/s10827-011-0320-5>. Preprint version: arXiv:1008.2839 (2010), <https://doi.org/10.48550/arXiv.1008.2839>.
