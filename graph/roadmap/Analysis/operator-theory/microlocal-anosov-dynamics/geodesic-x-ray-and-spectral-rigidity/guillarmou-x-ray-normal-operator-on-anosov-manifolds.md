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

**Regularized resolvent, positivity, and the constant mode.** Use the wavefront bound for the holomorphic resolvent parts to control the regularized kernel. Establish the variance identity for smooth mean-zero inputs and deduce nonnegativity. Relate the smooth coboundary characterization to vanishing of closed-orbit integrals by smooth Livšic regularity. Show how the constant function on $SM$ gives the solenoidal metric-power direction in even rank, and why there is no constant direction in odd rank. Verify that the tensor operator is self-adjoint and nonnegative, annihilates potential tensors, and has solenoidal range.

**Pushforward and principal symbol.** Use the finite-time splitting and the weighted kernel pushforward to exclude off-diagonal singularities by wavefront calculus. Analyze the short-time kernel to prove that $\Pi_m$ is a classical pseudodifferential operator of order $-1$, compute its principal symbol by stationary phase over $\{v\in S_xM:\xi(v)=0\}$, and prove ellipticity on the solenoidal symbol subspace.

**Solenoidal parametrix, kernel, and stability.** Construct the solenoidal parametrix and deduce Fredholmness from $H^s_{\mathrm{sol}}$ to $H^{s+1}_{\mathrm{sol}}$ for every real $s$, with finite-dimensional smooth kernel. Identify that kernel with the solenoidal X-ray kernel in odd rank and with its direct sum with the symmetrized metric-power line in even rank. Under $s$-injectivity, prove $\|f\|_{H^{-1/2}}\leq C\|\Pi_m f\|_{H^{1/2}}$ on the mean-zero solenoidal subspace, noting that the mean-zero condition is automatic in odd rank.

## Depends on


- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)
- [Zero resonance, ergodicity, and the invariant volume measure](../pollicott-ruelle-resonances-and-mixing/zero-resonance-and-srb-measure.md)
- [Regularized resolvent sum of a mixing Anosov flow](anosov-regularized-resolvent-sum.md)

## Proof depends on


- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)
- [Zero resonance, ergodicity, and the invariant volume measure](../pollicott-ruelle-resonances-and-mixing/zero-resonance-and-srb-measure.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)
- [Smooth kernel of the Anosov resolvent sum](anosov-resolvent-smooth-kernel.md)
- [Finite-time splitting of the forward resolvent finite part](anosov-forward-finite-part-splitting.md)
- [Tensor normal kernel as a weighted pushforward](xray-tensor-kernel-weighted-pushforward.md)

## Sources

- C. Guillarmou, *Invariant distributions and X-ray transform for Anosov flows*, J. Differential Geom. 105 (2017), no. 2, 177–208, Theorem 1.1 and §3, [DOI: 10.4310/jdg/1486522813](https://doi.org/10.4310/jdg/1486522813).
- C. Guillarmou and T. Lefeuvre, *The marked length spectrum of Anosov manifolds*, Ann. of Math. (2) 190 (2019), no. 1, 321–344, Theorem 2.6 and §2.3, [DOI: 10.4007/annals.2019.190.1.6](https://doi.org/10.4007/annals.2019.190.1.6).
