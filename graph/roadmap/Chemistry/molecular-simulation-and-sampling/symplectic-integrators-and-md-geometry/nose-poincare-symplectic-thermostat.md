# Nose-Poincare Hamiltonian Thermostat

The Nose-Poincare Hamiltonian reproduces Nose-Hoover dynamics in real time on its zero energy level while remaining a genuine Hamiltonian system, so it admits symplectic reversible integrators, and its microcanonical measure projects to the canonical distribution.

Let $q\in\mathbb{R}^{n}$ with $n\ge1$, $M$ symmetric positive definite, $V:\mathbb{R}^n\to\mathbb{R}$ smooth, $H(q,p)=\tfrac12p^{\mathsf T}M^{-1}p+V(q)$, temperature parameter $\beta=1/(k_BT)>0$, thermostat mass $\mathcal M>0$ and a constant $H_0\in\mathbb{R}$. On $\{(q,\tilde p,s,p_s): s>0\}$ define the Nose Hamiltonian and the Nose-Poincare Hamiltonian

$$
H_{\rm N}=\frac{\tilde p^{\mathsf T}M^{-1}\tilde p}{2s^2}+V(q)+\frac{p_s^2}{2\mathcal M}+\frac{n}{\beta}\ln s,\qquad H_{\rm NP}=s\,\bigl(H_{\rm N}-H_0\bigr).
$$

Theorem. (i) Zero is a regular value of $H_{\rm NP}$, and along any solution of Hamilton's equations for $H_{\rm NP}$ with $H_{\rm NP}=0$ the variables $p=\tilde p/s$ and $\zeta=p_s/\mathcal M$ satisfy the Nose-Hoover equations

$$
\dot q=M^{-1}p,\qquad \dot p=-\nabla V(q)-\zeta p,\qquad \dot\zeta=\frac{1}{\mathcal M}\Bigl(p^{\mathsf T}M^{-1}p-\frac{n}{\beta}\Bigr),\qquad \frac{d}{dt}\ln s=\zeta .
$$

(ii) $H_{\rm NP}$ is even in $(\tilde p,p_s)$, so the implicit midpoint rule applied to it is, for small $h$ on compact sets, a well-defined symplectic and symmetric map that is reversible under $(\tilde p,p_s)\mapsto(-\tilde p,-p_s)$. (iii) Assume $Z=\int e^{-\beta H(q,p)}dq\,dp<\infty$. Then for every bounded Borel $A$ on $\mathbb{R}^{2n}$,

$$
\int A(q,\tilde p/s)\,\delta\bigl(H_{\rm NP}\bigr)\,dq\,d\tilde p\,ds\,dp_s=C\int A(q,p)\,e^{-\beta H(q,p)}\,dq\,dp,\qquad C=\frac{\beta}{n}\sqrt{\frac{2\pi\mathcal M}{\beta}}\,e^{\beta H_0},
$$

where $\delta(H_{\rm NP})\,dq\,d\tilde p\,ds\,dp_s$ denotes the Liouville measure $d\sigma/|\nabla H_{\rm NP}|$ on the zero level set. Hence, if the zero-level dynamics is ergodic for this finite invariant measure, time averages of $A(q,p)$ equal canonical averages.

## Context

Nose-Hoover is the standard deterministic thermostat for constant-temperature molecular dynamics, but it is not Hamiltonian in real time; the Poincare time transformation restores Hamiltonian structure, so symplectic integration theory applies to thermostatted simulations.

## Depends on

None.

## Proof depends on

- [Invariant Measure of Non-Hamiltonian Flows via Phase-Space Compressibility](non-hamiltonian-compressibility-measure.md)

## Expansion

Part (i) is a direct computation of Hamilton's equations for $H_{\rm NP}=\tilde p^{\mathsf T}M^{-1}\tilde p/(2s)+sV+sp_s^2/(2\mathcal M)+(n/\beta)s\ln s-sH_0$, using $H_{\rm N}=H_0$ on the zero level to simplify $\dot p_s=p^{\mathsf T}M^{-1}p-(H_{\rm N}-H_0)-n/\beta$; regularity holds because at any critical point $\tilde p=0$ and then $\partial_sH_{\rm NP}=n/\beta\ne0$ on the zero level. Part (ii) uses that the implicit midpoint rule is symplectic and symmetric for every smooth Hamiltonian and commutes with linear involutions preserving the Hamiltonian. For (iii), substitute $\tilde p=sp$ (Jacobian $s^n$), write $\delta(s(H_{\rm N}-H_0))=s^{-1}\delta(H_{\rm N}-H_0)$, and integrate over $s$ using the unique root $s_*=\exp\bigl(\beta(H_0-H(q,p)-p_s^2/(2\mathcal M))/n\bigr)$, where $|\partial_s(H_{\rm N}-H_0)|=n/(\beta s_*)$, so that the $s$-integral equals $\beta s_*^{n}/n$ and the Gaussian $p_s$-integral gives $C$. Needed prerequisites are the coarea formula on regular level sets, the change-of-variables formula, and invariance of the Liouville measure on energy surfaces, a special case of the compressibility principle.

## Sources

- S. D. Bond, B. J. Leimkuhler, B. B. Laird, The Nose-Poincare method for constant temperature molecular dynamics, J. Comput. Phys. 151 (1999) 114-134. [doi:10.1006/jcph.1998.6171](https://doi.org/10.1006/jcph.1998.6171)
