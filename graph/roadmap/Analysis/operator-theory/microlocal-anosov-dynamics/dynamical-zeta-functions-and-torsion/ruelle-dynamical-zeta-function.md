# Ruelle dynamical zeta function

For a smooth Anosov flow $\varphi_t$ on a closed manifold $M$ and a flat complex bundle $E_\rho$ with monodromy $\rho : \pi_1(M) \to \mathrm{GL}(r, \mathbb{C})$, the Ruelle dynamical zeta function is the Euler product $\zeta_{R,\rho}(s) = \prod_{\gamma \in \mathcal{P}} \det(I - \rho(\gamma) e^{-s\ell(\gamma)})$ over primitive periodic orbits on a right half-plane.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{P}$ denote the set of primitive periodic orbits $\gamma$ of $\varphi_t$ with primitive period $\ell(\gamma) > 0$, and let $\rho : \pi_1(M) \to \mathrm{GL}(r, \mathbb{C})$ be a finite-dimensional representation (with unitary or orthogonal $\rho$ as the principal case, and $r = 1$, $\rho \equiv 1$ for the untwisted zeta function). For $\operatorname{Re} s > h_\rho$ sufficiently large (for any unitary representation $\rho$, the threshold equals the finite topological entropy $h_\rho = h_{\mathrm{top}}(\varphi)$, since periodic orbits of period $\le T$ grow at rate $e^{h_{\mathrm{top}}(\varphi) T}$), the **twisted Ruelle dynamical zeta function** is defined by the absolutely convergent Euler product

$$
\zeta_{R,\rho}(s) := \prod_{\gamma \in \mathcal{P}} \det\bigl(I - \rho(\gamma)\,e^{-s \ell(\gamma)}\bigr).
$$

In the untwisted case ($\rho \equiv 1$), this is the **Ruelle zeta function**

$$
\zeta_R(s) := \prod_{\gamma \in \mathcal{P}} \bigl(1 - e^{-s \ell(\gamma)}\bigr) \qquad (\operatorname{Re} s > h_{\mathrm{top}}(\varphi)),
$$

whose logarithmic derivative on $\{\operatorname{Re} s > h_{\mathrm{top}}(\varphi)\}$ is $\zeta_R'(s)/\zeta_R(s) = \sum_{\gamma \in \mathcal{P}} \sum_{m=1}^\infty \ell(\gamma) e^{-s m \ell(\gamma)}$. (Some authors define Ruelle's zeta function as the reciprocal $\zeta_R(s)^{-1}$.)

## Depends on

- [Hyperbolicity and finiteness of periodic orbits for Anosov flows](../anosov-and-contact-flows/periodic-orbit-nondegeneracy-and-poincare-map.md)

## Proof depends on

None.

## Sources

- D. Ruelle, *Zeta-functions for expanding maps and Anosov flows*, Invent. Math. 34 (1976), no. 3, 231–242, [DOI: 10.1007/BF01403069](https://doi.org/10.1007/BF01403069).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, eq. (1.1), [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, §3.2 and Proposition 18.1.1, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
