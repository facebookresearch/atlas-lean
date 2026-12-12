# Nenciu Exponential Adiabatic Theorem

For a Hamiltonian depending analytically on time with an isolated spectral part, transitions out of suitably corrected superadiabatic subspaces are exponentially small in the inverse adiabatic parameter, and transitions between asymptotic spectral subspaces are exponentially small.

Let $\mathcal{H}$ be a complex Hilbert space and, for $a>0$, let $S_a=\{z\in\mathbb{C}:|\mathrm{Im}\,z|<\,a\}$. Let $z\mapsto H(z)$ be an analytic family of bounded operators on $S_a$ with $H(s)$ self-adjoint for real $s$ and $\sup_{z\in S_a}\|H(z)\|<\infty$. Assume a uniform gap: for every real $s$ the spectrum splits as $\sigma(H(s))=\sigma_1(s)\cup\sigma_2(s)$ with $\mathrm{dist}(\sigma_1(s),\sigma_2(s))\ge g>0$, and let $P(s)$ be the spectral projection of $H(s)$ onto $\sigma_1(s)$. For $\varepsilon>0$ let $U_\varepsilon(s,s_0)$ be the propagator of $i\varepsilon\,\partial_sU=H(s)U$, $U_\varepsilon(s_0,s_0)=I$.

(i) For every bounded interval $[s_0,s_1]$ there exist $\varepsilon_0>0$, $c>0$, $C<\infty$ and orthogonal projections $P_\varepsilon(s)$ (superadiabatic projections, obtained by optimally truncating the adiabatic expansion) such that for $0<\varepsilon<\varepsilon_0$ and $s\in[s_0,s_1]$,

$$
\|P_\varepsilon(s)-P(s)\|\le C\varepsilon,\qquad \bigl\|\bigl(I-P_\varepsilon(s)\bigr)U_\varepsilon(s,s_0)P_\varepsilon(s_0)\bigr\|\le Ce^{-c/\varepsilon}.
$$

(ii) Assume in addition that $\int_{\mathbb{R}}\sup_{|y|<\,a}\|H'(x+iy)\|\,(1+|x|)^{k}\,dx<\infty$ for every $k\ge0$, so that $H(s)$ has norm limits $H_\pm$ as $s\to\pm\infty$ and $P(s)\to P_\pm$. Then the limit $U_\varepsilon(+\infty,-\infty)$ exists in the interaction picture and the total transition probability out of the initial spectral subspace satisfies

$$
\bigl\|\bigl(I-P_+\bigr)\,\Omega_\varepsilon\,P_-\bigr\|\le Ce^{-c/\varepsilon},
$$

where $\Omega_\varepsilon=\lim_{s\to+\infty,\ s_0\to-\infty}e^{iH_+s/\varepsilon}U_\varepsilon(s,s_0)e^{-iH_-s_0/\varepsilon}$, with constants $c,C>0$ independent of $\varepsilon\in(0,\varepsilon_0)$.

## Context

Exponentially small adiabatic transition probabilities explain why nonadiabatic transitions between well-separated electronic states in slow collisions are governed by complex crossing points, as in the Landau-Dykhne formula, and why higher-order adiabatic corrections cannot remove them.

## Depends on

None.

## Proof depends on

None.

## Expansion

One constructs formal superadiabatic projections $P^{(n)}(s)=P(s)+\varepsilon P_1(s)+\dots+\varepsilon^nP_n(s)$ satisfying the adiabatic equation $i\varepsilon\dot P^{(n)}=[H,P^{(n)}]+O(\varepsilon^{n+1})$ recursively, using the reduced resolvent and the gap. Cauchy estimates on the strip $S_a$ give Gevrey bounds $\|P_n\|\le C_0 C_1^n n!$, so the remainder after truncation at $n\approx 1/(eC_1\varepsilon)$ is $O(e^{-c/\varepsilon})$, and Kato's projection-to-isometry construction converts $P^{(n)}$ into orthogonal projections. Part (ii) follows because all $P_k(s)$ decay as $s\to\pm\infty$ under the integrability assumption, so the superadiabatic projections coincide with $P_\pm$ asymptotically. Prerequisites include analytic operator families, Riesz projections, Cauchy estimates for operator-valued functions, factorial recursion bounds, and optimal truncation of asymptotic series.

## Sources

- [G. Nenciu, Linear adiabatic theory. Exponential estimates, Commun. Math. Phys. 152, 479-496 (1993)](https://doi.org/10.1007/BF02096616)
