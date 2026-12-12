# Mean-kernel approximation of the homogenized two-population neural field

**The field.** Let $u_e(x,y,t)$ and $u_i(x,y,t)$ be excitatory and inhibitory membrane potentials at macroscopic position $x \in \mathbb{R}$ and microscopic position $y \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$, so that a state is a pair of functions in $B = BC(\mathbb{R} \times \mathbb{T})$ with the sup norm, and the phase space is $B \times B$ with the norm $\|(f,g)\| = \|f\|_B + \|g\|_B$. The homogenized two-population neural field (the two-scale limit of a Hopfield-type field with periodically modulated connectivity) is

$$\partial_t u_e = -u_e + \omega_{ee} \otimes\otimes P_e(u_e - \theta_e) - \omega_{ie} \otimes\otimes P_i(u_i - \theta_i),$$

$$\tau\,\partial_t u_i = -u_i + \omega_{ei} \otimes\otimes P_e(u_e - \theta_e) - \omega_{ii} \otimes\otimes P_i(u_i - \theta_i),$$

where $(\omega \otimes\otimes P)(x,y,t) = \int_{\mathbb{R}}\int_{\mathbb{T}} \omega(x - x', y - y') P(u(x',y',t))\,dy'\,dx'$, $\tau > 0$ is the relative inhibition time, and the index of a kernel $\omega_{qp}$ is its source $q$ and then its target $p$. The solutions are the mild solutions: sup-norm continuous paths that satisfy the variation-of-constants form of these equations (see [Is Mild](is-mild.md); the system is the [Circuit](circuit.md) with its [Speed](speed.md) and [Drive](drive.md)). The kernels $\omega_{qp}(x,y) = \sigma_{qp}(y)^{-1}\Phi_{qp}\big(x/\sigma_{qp}(y)\big)$ dilate a nonnegative line density $\Phi_{qp}$ of mass one by a positive continuous $1$-periodic scale $\sigma_{qp}$, and each firing rate $P_q$ is a continuous function with values in $[0,1]$ and a Lipschitz constant $L_q$. For $P_q(u) = S(\beta_q u)$ with $S : \mathbb{R} \to [0,1]$ differentiable with $S' \ge 0$ bounded, $L_q = \beta_q S'_{max}$, where $S'_{max} = \sup S'$.

**Theorem (continuous dependence on the kernels).** Let $\langle\omega_{qp}\rangle(x) = \int_{\mathbb{T}} \omega_{qp}(x,y)\,dy$ be the average kernel, let $U = (u_e, u_i)$ be a mild solution of the field on $[0,T]$ with $T \ge 0$, let $U_{\langle\rangle} = (\varphi_e, \varphi_i)$ be a mild solution on $[0,T]$ of the translation-invariant field on $\mathbb{R}$ with kernels $\langle\omega_{qp}\rangle$ (see [Is Line Mild](is-line-mild.md) and [Line Drive](line-drive.md)), regarded as functions of $(x,y)$ that do not depend on $y$, and let

$$D(t) = \|U - U_{\langle\rangle}\|_{B \times B}(t) = \|u_e - \varphi_e\|_B + \|u_i - \varphi_i\|_B$$

(see [Separation](separation.md)); the initial states need not agree. With the kernel defects $\Delta K_{qp} = \int_{\mathbb{R}}\int_{\mathbb{T}} |\omega_{qp}(x,y) - \langle\omega_{qp}\rangle(x)|\,dy\,dx$, which add up for each target as in [Defect](defect.md), and with $\gamma = \max(L_e, L_i)$ (see [Gain](gain.md); $\gamma = \beta_{max} S'_{max}$ with $\beta_{max} = \max(\beta_e, \beta_i)$ for rates of the form above),

$$D(T) \le M(T)\exp\!\Big[\big(1 + \tfrac{1}{\tau}\big)\gamma\, T\Big], \qquad M(T) = D(0) + \Big[\Delta K_{ee} + \Delta K_{ie} + \tfrac{1}{\tau}\big(\Delta K_{ei} + \Delta K_{ii}\big)\Big] T.$$

Hence in the shallow firing-rate regime $(1 + 1/\tau)\gamma T \ll 1$ and for weak microstructure (small $\Delta K_{qp}$) the homogenized dynamics is approximated over finite times by the translation-invariant model with averaged kernels.

## Expansion

Normalization of the kernels and $0 \le P_q \le 1$ give $0 \le \omega_{qp} \otimes\otimes P_q \le 1$, so each equation is a linear decay driven by a forcing in $[0,1]$. For the theorem, subtract the two systems, split each nonlocal difference into a kernel difference (bounded by $\Delta K_{qp}$ since $0 \le P \le 1$) and a firing-rate difference (bounded by $L_q$ times the sup-norm difference, using $\int\int \omega_{qp} = 1$), integrate in time and apply Gronwall's inequality.

## Remarks

The source's further results, which are not part of the statement above. On boundedness, the source writes: "Now, by using (6)–(11), we find the uniform bounds $0 \le (\omega_{qp} \otimes\otimes P_q(u_q - \theta_q))(x,y,t) \le 1$ [...] from which it follows that each component of the solution of (4) satisfies the comparison property $\|u_q - u_q^{(0)}\|_B(t) \le 1 - \exp[-t/\tau_q]$, $q = e, i$", where $u_q^{(0)}$ is the solution with all nonlocal terms omitted and $\tau_e = 1$, $\tau_i = \tau$ (Section 2, Eq. (14)). It continues: "If $|U_q(x,y)| \le 1$ for all $(x,y) \in \mathbb{R} \times \mathbb{T}$, then $|u_q(x,y,t)| \le 1$ for all $(x,y,t) \in \mathbb{R} \times \mathbb{T} \times \mathbb{R}_0^+$. This means that the subset $A = \{u_q;\ |u_q| \le 1\}$ of the phase space is a global attractor for the evolution prescribed by model (4). By appealing to property (14), we also conclude that the nonlinear stage of any instabilities leading to pattern formation will eventually be saturated within the present modeling framework." The comparison bound for mild solutions is `Circuit.IsMild.decay` and the invariance of the unit ball is `Circuit.IsMild.unit_box`, in `Domains.Biology.Neuroscience.HomogenizedField.MeanKernelEstimate`; no declaration states the source's attractor and saturation conclusions beyond that invariance. The source states the theorem for kernels with $\Phi$ even, $\int |\xi|^r\Phi(\xi)\,d\xi < \infty$ for some $r \ge 1$ and $\sigma_{qp}$ of class $C^r$ in $y$; the statement above does not need these. The source treats well-posedness in $B \times B$ by "proceeding in a way analogous to Potthast et al."; the statement above assumes the two solutions are given.

## Sources

- K. Kolodina, J. Wyller, A. Oleynik, M. P. Sorensen, Pattern formation in a 2-population homogenized neuronal network model, Journal of Mathematical Neuroscience (2021), Section 2 (Eqs. 4 to 19, Theorem 1) and Appendix A (Lemma 1). <https://doi.org/10.1186/s13408-021-00107-1> PMCID: PMC8236021
