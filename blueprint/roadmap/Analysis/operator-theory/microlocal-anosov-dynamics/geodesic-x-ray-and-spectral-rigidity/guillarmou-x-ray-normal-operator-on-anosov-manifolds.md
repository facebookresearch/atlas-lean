# Guillarmou's microlocal X-ray normal operator on Anosov manifolds

On a closed Anosov manifold $(M, g)$, pushing forward $\Pi = R_+(0) + R_-(0)$ yields a nonnegative operator $\Pi_m = \pi_{m*} \Pi \pi_m^*$ that is elliptic of order $-1$ on divergence-free symmetric $m$-tensors, with kernel $\ker(I_m|_{\ker\delta})$ (odd $m$) or $\ker(I_m|_{\ker\delta}) \oplus \mathbb{R}\,\sigma(g^{\otimes m/2})$ (even $m$).

Let $(M, g)$ be a closed connected smooth Riemannian manifold of dimension $n \ge 2$ with Anosov geodesic flow $\varphi_t = e^{tX}$ on $SM$, normalized Liouville measure $\mu$, and let $m \ge 0$ be an integer. Let $R_\pm(0)$ denote the holomorphic parts at $s = 0$ of the forward and backward resolvents $(\pm X + s)^{-1}$ (acting orthogonally to constants, so $R_\pm(0)(1) = 0$), and define $\Pi := R_+(0) + R_-(0) : C^\infty(SM) \to \mathcal{D}'(SM)$ and

$$
\Pi_m := \pi_{m*} \Pi \pi_m^* : C^\infty(M; S^m T^*M) \longrightarrow \mathcal{D}'(M; S^m T^*M),
$$

where $\pi_{m*}$ is the formal $L^2$-adjoint of $\pi_m^*$. Note that for even $m = 2k$, the symmetrized metric power $\sigma(g^{\otimes k})$ is divergence-free ($\nabla g = 0$) and satisfies $\pi_{2k}^*(\sigma(g^{\otimes k})) = 1$, hence lies in $\ker \Pi_{2k}$ even though $I_{2k}(\sigma(g^{\otimes k})) \equiv 1 \neq 0$.

**Theorem (Guillarmou, Guillarmou–Lefeuvre).**

**Microlocal structure and ellipticity.** $\Pi_m$ is a classical pseudodifferential operator of order $-1$ on $M$ that is self-adjoint and nonnegative on $L^2(M; S^m T^*M)$, vanishes on potential tensors $D p$ (and takes values in solenoidal tensors $\ker \delta$), and is elliptic on divergence-free symmetric $m$-tensors $\ker \delta$.

**Fredholm kernel and stability.** For every $s \in \mathbb{R}$, the operator on divergence-free Sobolev $m$-tensors

$$
\Pi_m : H^s_{\mathrm{sol}}(M; S^m T^*M) \longrightarrow H^{s+1}_{\mathrm{sol}}(M; S^m T^*M)
$$

is Fredholm with finite-dimensional smooth kernel equal to

$$
\ker\bigl(\Pi_m\big|_{\ker \delta}\bigr) = \begin{cases} \ker\bigl(I_m\big|_{\ker \delta}\bigr) & \text{if } m \text{ is odd}, \\ \ker\bigl(I_m\big|_{\ker \delta}\bigr) \oplus \mathbb{R}\,\sigma(g^{\otimes m/2}) & \text{if } m \text{ is even}. \end{cases}
$$

In particular, whenever $I_m$ is $s$-injective, there exists $C > 0$ such that every solenoidal $f \in H^{-1/2}(M; S^m T^*M)$ satisfying the mean-zero condition $\langle \pi_m^* f, 1 \rangle_{L^2(SM)} = 0$ (which holds automatically for odd $m$) obeys the coercive stability estimate

$$
\|f\|_{H^{-1/2}(M; S^m T^*M)} \le C \|\Pi_m f\|_{H^{1/2}(M; S^m T^*M)}.
$$

## Expansion

A complete expansion of Guillarmou's normal operator construction should establish:

**Regularized resolvent $\Pi = R_+(0) + R_-(0)$ and positivity.** Use the wavefront set bound on the holomorphic parts $R_\pm(0)$ of the forward and backward resolvents at $\lambda = 0$ together with the variance identity for smooth mean-zero $u \in C^\infty(SM)$ ($\int_{SM} u\,d\mu = 0$),

$$
\langle \Pi u, u \rangle_{L^2(SM)} = \lim_{T \to \infty} \frac{1}{T} \left\| \int_0^T u \circ \varphi_r\,dr \right\|_{L^2(SM)}^2 \ge 0,
$$

to show that $\ker \Pi$ consists of smooth coboundaries plus constants (by the smooth Livšic theorem), which accounts for the extra constant mode $\sigma(g^{\otimes m/2})$ in $\ker(\Pi_m|_{\ker \delta})$ for even $m$.

**Pushforward of the resolvent kernel to $M \times M$.** Apply the wavefront pushforward calculus to $\pi_{m*} \Pi \pi_m^*$ to prove $\Pi_m \in \Psi^{-1}(M; S^m T^*M)$ and compute its principal symbol on $\ker \delta$ via stationary phase over the equatorial sphere $\{v \in S_x M : \langle \xi, v \rangle = 0\}$.

**Solenoidal elliptic parametrix.** Construct a solenoidal parametrix to deduce Fredholmness $H^s_{\mathrm{sol}} \to H^{s+1}_{\mathrm{sol}}$, smoothness of $\ker(\Pi_m|_{\ker\delta})$, and the $H^{-1/2} \to H^{1/2}$ stability inequality under $s$-injectivity and $\langle \pi_m^* f, 1 \rangle = 0$.

## Depends on

- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)
- [Zero resonance, ergodicity, and the invariant volume measure](../pollicott-ruelle-resonances-and-mixing/zero-resonance-and-srb-measure.md)

## Proof depends on

- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)
- [Zero resonance, ergodicity, and the invariant volume measure](../pollicott-ruelle-resonances-and-mixing/zero-resonance-and-srb-measure.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Sources

- C. Guillarmou, *Invariant distributions and X-ray transform for Anosov flows*, J. Differential Geom. 105 (2017), no. 2, 177–208, Theorem 1.1 and §3, [DOI: 10.4310/jdg/1486522813](https://doi.org/10.4310/jdg/1486522813).
- C. Guillarmou and T. Lefeuvre, *The marked length spectrum of Anosov manifolds*, Ann. of Math. (2) 190 (2019), no. 1, 321–344, Theorem 2.6 and §2.3, [DOI: 10.4007/annals.2019.190.1.6](https://doi.org/10.4007/annals.2019.190.1.6).
