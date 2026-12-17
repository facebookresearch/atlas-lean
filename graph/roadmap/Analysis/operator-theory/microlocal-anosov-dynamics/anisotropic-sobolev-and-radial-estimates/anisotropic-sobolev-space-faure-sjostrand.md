# Faure–Sjöstrand anisotropic Sobolev spaces

For any smooth variable order $m \in C^\infty(S^*M; \mathbb{R})$ with $G(x, \xi) = m(x, \xi) \log \langle \xi \rangle$, the space $H^{G}(M; \mathcal{E})$ consists of distributions mapped into $L^2(M; \mathcal{E})$ by an invertible elliptic operator $A_G \in \Psi^{m(x,\xi)}_{1-\delta,\delta}(M; \mathcal{E})$; taking $s G_m$ ($s > 0$) yields $H^{sG}(M; \mathcal{E})$.

Let $M$ be a closed smooth manifold equipped with a smooth positive density, let $\mathcal{E} \to M$ be a smooth Hermitian vector bundle, and let $m \in C^\infty(S^*M; \mathbb{R})$ be any smooth real-valued order function (smoothed near $\xi = 0$ to define $G(x, \xi) = m(x, \xi) \log \langle \xi \rangle$). Fix $\delta \in (0, \frac{1}{2})$ and choose an elliptic variable-order pseudodifferential operator

$$
A_{G} \in \Psi^{m(x, \xi)}_{1-\delta, \delta}(M; \mathcal{E})
$$

with principal symbol $\exp(G(x, \xi)) = \langle \xi \rangle^{m(x, \xi)} \mathrm{id}_{\mathcal{E}}$ that is invertible on $C^\infty(M; \mathcal{E})$ and $\mathcal{D}'(M; \mathcal{E})$. The **variable-order Sobolev space** $H^{G}(M; \mathcal{E})$ is defined as the Hilbert space

$$
H^{G}(M; \mathcal{E}) := A_{G}^{-1}\bigl(L^2(M; \mathcal{E})\bigr), \qquad \|u\|_{H^{G}} := \|A_{G} u\|_{L^2(M; \mathcal{E})}.
$$

When $G = G_m$ is a Faure–Sjöstrand escape function for an Anosov flow with $-1 \le m \le 1$ (taking $\langle \xi \rangle = (1 + |\xi|^2)^{1/2}$ from the same smooth fiber norm $|\cdot|$, so $m \log \langle \xi \rangle$ agrees with $m \log |\xi|$ up to lower order) and $s > 0$, $H^{sG}(M; \mathcal{E})$ is the **Faure–Sjöstrand anisotropic Sobolev space** satisfying $H^s \hookrightarrow H^{sG} \hookrightarrow H^{-s}$. Given a first-order generator $\mathbf{P} = -i \mathcal{L}_X$ of a smooth flow lift on $\mathcal{E}$, its **graph domain** is defined as

$$
\mathcal{D}_{sG} := \bigl\{u \in H^{sG}(M; \mathcal{E}) : \mathbf{P} u \in H^{sG}(M; \mathcal{E})\bigr\}, \qquad \|u\|_{\mathcal{D}_{sG}} := \|u\|_{H^{sG}} + \|\mathbf{P} u\|_{H^{sG}}.
$$

## Expansion

A complete expansion of this definition should supply:

- **Variable-order operator calculus:** Extend the scalar symbol class to endomorphism-valued symbols and define the quantized classes $\Psi^{m(x,\xi)}_{1-\delta,\delta}(M;\mathcal E)$ for $0<\delta<1/2$. Establish composition, formal adjoints, and $L^2$-boundedness for operators of order zero.
- **Elliptic parametrices and invertible weights:** Construct a two-sided variable-order parametrix for $A_G$ modulo smoothing operators. Justify index invariance along $t\mapsto tm$ for $0\le t\le 1$ to obtain index zero, prove that a finite-rank smoothing perturbation makes the weight invertible, and show that different choices of invertible weight for the same $G$ give equivalent norms on the same space.

## Depends on


- [Existence of a Faure–Sjöstrand escape function on the cotangent bundle](anosov-escape-function-on-cotangent-bundle.md)
- [Hörmander's wavefront set](../../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [Scalar variable-order symbol class](variable-order-symbol-class.md)

## Proof depends on

None.

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, Definition 1.1 and §3.1, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §3.1 and Appendix C, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, AMS, 2019, Appendix E, [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
