# Hessian of the logarithmic phase at a smooth critical point

**Lemma (Pemantle, Wilson and Melczer, §8.4.1, Lemma 8.22).** Let $d\ge2$, let $H$ be holomorphic near $w\in(\mathbb C\setminus\{0\})^d$, and suppose $H(w)=0$ and $H_{z_d}(w)\ne0$. Let $r=(r_1,\ldots,r_d)$ be a nonzero real direction for which $w$ is critical: $r$ is proportional to $(w_kH_{z_k}(w))_{k=1}^d$. In particular, $r_d\ne0$. Write $z_d=g(z_1,\ldots,z_{d-1})$ for the local implicit graph of $H=0$ through $w$.

For real $\theta=(\theta_1,\ldots,\theta_{d-1})$ near zero, define

$$
\varphi(\theta)=\log\!\left(\frac{g(w_1 e^{\mathrm i\theta_1},\ldots,w_{d-1}e^{\mathrm i\theta_{d-1}})}{w_d}\right)+\frac{\mathrm i}{r_d}\sum_{k=1}^{d-1}r_k\theta_k,
$$

where $\mathrm i$ is the imaginary unit and the local logarithm is chosen with $\log 1=0$. Set $U_{ij}=w_iw_jH_{z_i z_j}(w)/(w_dH_{z_d}(w))$ for $1\le i,j\le d$ and $V_i=r_i/r_d$ for $1\le i<d$. For $1\le i,j<d$, the Hessian entry at zero is

$$
\partial_{\theta_i}\partial_{\theta_j}\varphi(0)=
\begin{cases}
V_iV_j+U_{ij}-V_jU_{id}-V_iU_{jd}+V_iV_jU_{dd}, & i\ne j,\\
V_i+V_i^2+U_{ii}-2V_iU_{id}+V_i^2U_{dd}, & i=j.
\end{cases}
$$

## Depends on

- [Implicit function theorem](implicit-function-theorem.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §8.4.1, printed p. 255 for the critical-point rank condition and printed p. 256, Lemma 8.22, equations (8.7)–(8.8), for the phase and its Hessian. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
