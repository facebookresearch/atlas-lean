# Nonlocal energy space and volume-constrained subspace

For a bounded open domain $\Omega \subset \mathbb{R}^d$ with interaction horizon $\delta > 0$, the nonlocal energy space $V_\delta(\Omega \cup \Omega_{\mathcal{I}})$ consists of $L^2$ functions with finite nonlocal interaction seminorm, and its constrained subspace enforces volume constraints on the collar $\Omega_{\mathcal{I}}$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open set, and let $\delta > 0$. Define the nonlocal interaction domain (collar)

$$
\Omega_{\mathcal{I}} = \{ y \in \mathbb{R}^d \setminus \Omega : \operatorname{dist}(y, \Omega) < \delta \}
$$

and set $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$. Let $\gamma_\delta \ge 0$ be a measurable symmetric kernel on $\widehat{\Omega} \times \widehat{\Omega}$ ($\gamma_\delta(x, y) = \gamma_\delta(y, x)$ a.e.) supported in $\{(x, y) : |x - y| \le \delta\}$ such that

$$
\operatorname*{ess\,sup}_{x \in \widehat{\Omega}} \int_{\widehat{\Omega}} \min\bigl(1, |x - y|^2\bigr)\,\gamma_\delta(x, y)\,dy < \infty.
$$

**(1) Nonlocal energy seminorm and space.** For measurable $u : \widehat{\Omega} \to \mathbb{R}$, the nonlocal energy seminorm is

$$
|u|_{V_\delta(\widehat{\Omega})} = \left( \int_{\widehat{\Omega}} \int_{\widehat{\Omega}} (u(y) - u(x))^2 \,\gamma_\delta(x, y)\,dy\,dx \right)^{1/2}.
$$

The nonlocal energy space $V_\delta(\widehat{\Omega})$ consists of all $u \in L^2(\widehat{\Omega})$ with $|u|_{V_\delta(\widehat{\Omega})} < \infty$, equipped with the Hilbert norm

$$
\|u\|_{V_\delta(\widehat{\Omega})} = \Bigl(\|u\|_{L^2(\widehat{\Omega})}^2 + |u|_{V_\delta(\widehat{\Omega})}^2\Bigr)^{1/2}.
$$

**(2) Volume-constrained subspace.** For a measurable constraint subset $\Omega_{\mathcal{I}_d} \subseteq \Omega_{\mathcal{I}}$ with positive Lebesgue measure ($|\Omega_{\mathcal{I}_d}| > 0$, typically $\Omega_{\mathcal{I}_d} = \Omega_{\mathcal{I}}$), the homogeneous Dirichlet volume-constrained subspace is

$$
V_{\delta, c}(\widehat{\Omega}) = \bigl\{ u \in V_\delta(\widehat{\Omega}) : u = 0 \text{ a.e. on } \Omega_{\mathcal{I}_d} \bigr\},
$$

which is a closed linear subspace of $V_\delta(\widehat{\Omega})$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *Analysis and Approximation of Nonlocal Diffusion Problems with Volume Constraints*, SIAM Review 54(4) (2012), 667–696](https://doi.org/10.1137/110833294), Sections 2.1 and 4.1.
- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *A Nonlocal Vector Calculus, Nonlocal Volume-Constrained Problems, and Nonlocal Balance Laws*, Math. Models Methods Appl. Sci. 23(3) (2013), 493–540](https://doi.org/10.1142/s0218202512500546), Section 4.1.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 2, Section 2.2.
