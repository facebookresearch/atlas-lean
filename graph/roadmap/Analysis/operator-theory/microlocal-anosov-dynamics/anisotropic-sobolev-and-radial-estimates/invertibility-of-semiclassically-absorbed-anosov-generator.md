# Invertibility of the semiclassically absorbed Anosov generator

**Lemma (Dyatlov–Zworski, Proposition 3.4, invertibility part).** Let $X$ generate a smooth Anosov flow on a closed manifold $M$ of dimension $n$. On the complexified exterior-form bundle $\mathcal E=\bigoplus_{j=0}^{n}\Lambda^j T^*M\otimes\mathbb C$, set $\mathbf P=-i\mathcal L_X$, where $\mathcal L_X$ is the Lie derivative. Fix a smooth Hermitian metric on $\mathcal E$ and a smooth positive density on $M$; the resulting $L^2(M;\mathcal E)$ pairing defines formal adjoints. Write $p(x,\xi)=\xi(X(x))$ for the scalar principal symbol and $H_p$ for its Hamilton vector field. If $E_s$ and $E_u$ are the stable and unstable tangent bundles, use the convention that $E_s^*$ annihilates $\mathbb RX\oplus E_s$ and $E_u^*$ annihilates $\mathbb RX\oplus E_u$.

Choose a smooth degree-zero homogeneous function $m_G:T^*M\setminus 0\to[-1,1]$ equal to $1$ near $E_s^*\setminus 0$ and $-1$ near $E_u^*\setminus 0$, with $H_pm_G\le0$. Fix a smooth fiber norm $|\xi|$ and a smooth compactly supported cutoff $\chi$ on $T^*M$ equal to $1$ near the zero section. For $s>0$ and $0<h\le1$, choose a scalar semiclassical pseudodifferential weight $G(h)\in\Psi_h^{0+}(M)$, of arbitrarily small positive order, with principal symbol $g=(1-\chi)m_G\log|\xi|$ and semiclassical wavefront set disjoint from the zero section. Define $H^{sG(h)}=e^{-sG(h)}L^2(M;\mathcal E)$ with norm $\|e^{sG(h)}u\|_{L^2}$, and $\mathcal D_{sG(h)}=\{u\in H^{sG(h)}:h\mathbf Pu\in H^{sG(h)}\}$ with the graph norm. The derivative in the domain definition is distributional.

Fix $C_0>0$ and take $\delta>0$ sufficiently small. Let $Q_\delta\in\Psi_h^0(M)$ be an order-zero semiclassical pseudodifferential operator acting diagonally on $\mathcal E$ with a common scalar principal symbol $q_\delta$. Require $q_\delta\ge0$ everywhere and $q_\delta>0$ on $\{|\xi|\le\delta/2\}$. Require also that its semiclassical operator wavefront set $\operatorname{WF}_h(Q_\delta)$ be compact in $T^*M$ and contained in $\{|\xi|<\delta\}$ inside the fiber-radial compactification $\overline{T^*M}$. For $s$ sufficiently large and then $h$ sufficiently small, the operator

$$
P_\delta(z)=h\mathbf P-iQ_\delta-z:\mathcal D_{sG(h)}\longrightarrow H^{sG(h)}
$$

is bijective for $z\in\mathbb C$ with $-C_0h\le\operatorname{Im}z\le1$ and $|\operatorname{Re}z|\le h^{1/2}$. Its inverse has norm at most $Ch^{-1}$ from $H^{sG(h)}$ to itself, for some $C>0$ independent of $h$ and $z$ in this window. For each fixed $h>0$, $Q_\delta$ is smoothing.

**Proof.** The wavefront condition excludes the entire boundary at fiber infinity. In local coordinates the full symbol of $Q_\delta$ therefore decays, with all derivatives, faster than every inverse power of $|\xi|$ near infinity at fixed $h$. The part of the symbol in a bounded fiber region is smooth and compactly supported in $\xi$ after a cutoff. Both parts give smooth kernels at fixed $h$, so $Q_\delta$ is smoothing.

Write $f=P_\delta(z)u$. To estimate $u$, localize by order-zero semiclassical cutoffs. Conjugation by $e^{sG(h)}$ carries these cutoffs to order-zero operators with no larger wavefront set and converts the weighted norm to $L^2$. The conjugated equation has the imaginary-symbol contribution $shH_pg$ from the commutator with $h\mathbf P$. The commutator with $Q_\delta$ is negligible to all orders in $h$ because its wavefront set is disjoint from that of $G(h)$ for small $\delta$. At large $|\xi|$, $H_pg=(H_pm_G)\log|\xi|+m_G H_p\log|\xi|$; the first term is nonpositive and the second is bounded. Thus the imaginary symbol is nonpositive at the order used for forward propagation, modulo order-zero terms of size $O(h)$: $-q_\delta$ is nonpositive and $-\operatorname{Im}z\le C_0h$. Write $\kappa$ for projection of nonzero covectors to the cosphere boundary of $\overline{T^*M}$. There are five regions to control:

1. **Elliptic region.** Away from the characteristic set of $p$, or in $\{|\xi|<\delta/2\}$, the conjugated operator is elliptic. In the second region the absorber supplies ellipticity, since $q_\delta>0$ and the possible negative part of $\operatorname{Im}z$ is only $O(h)$. The elliptic estimate bounds the localized weighted norm by a constant times the norm of a localization of $f$, up to a negligible remainder.
2. **Radial source $\kappa(E_s^*)$.** Here $m_G=1$, so the weighted norm is microlocally equivalent to the ordinary semiclassical Sobolev norm of order $s$. Taking $s$ above the source threshold supplies the initial regularity in the radial source estimate. That estimate bounds the localized norm of $u$ by $h^{-1}$ times a localized norm of $f$, up to a negligible remainder.
3. **Other characteristic points with a nonzero stable cotangent component.** Backward Hamilton flow takes a small neighborhood of each such point into the source neighborhood. Forward propagation bounds the localized norm by the source norm just obtained plus $h^{-1}$ times the norm of $f$ localized along the intervening flow segment. This also treats points on the characteristic cosphere boundary away from the sink and the source.
4. **Finite nonzero points of $E_u^*$.** The backward Hamilton flow contracts these covectors toward the zero section. It takes a small neighborhood of each point into $\{|\xi|<\delta/2\}$ in finite time. Forward propagation then gives the same bound as in the preceding region, now starting with the elliptic estimate in the absorbing region.
5. **Radial sink $\kappa(E_u^*)$.** Here $m_G=-1$, and the corresponding ordinary semiclassical Sobolev order is $-s$. Below the sink threshold, the radial sink estimate bounds the localized norm of $u$ by $h^{-1}$ times a localized norm of $f$ plus a norm localized near, but away from, the sink itself. The preceding regions control this last norm.

A finite microlocal partition on $\overline{T^*M}$ combines the bounds. Normalize nonzero $u$ to have weighted norm one; the negligible remainders are then $O(h^N)$ for every $N>0$ and can be absorbed for small $h$. Scaling back gives

$$
\|u\|_{H^{sG(h)}}\le Ch^{-1}\|P_\delta(z)u\|_{H^{sG(h)}}.
$$

For the adjoint, apply the same argument to $-P_\delta(z)^*=-h\mathbf P^*-iQ_\delta^*+\overline z$ with weight $-G(h)$. Its real principal symbol is $-p$, so the flow reverses and the source and sink exchange roles. The opposite order function $-m_G$ is positive at the new source and negative at the new sink, and $(-H_p)(-m_G)=H_pm_G\le0$. The principal symbol of $Q_\delta^*$ is still $q_\delta$, and $-\overline z$ is in the same spectral window. Increasing the threshold for $s$ if necessary gives

$$
\|v\|_{H^{-sG(h)}}\le Ch^{-1}\|P_\delta(z)^*v\|_{H^{-sG(h)}}
$$

on the maximal adjoint graph domain. This domain is $\mathcal D_{-sG(h)}$: $\mathbf P^*-\mathbf P$ is a smooth bundle endomorphism because the principal symbol is real and scalar, and order-zero multiplication is bounded on the opposite-weight space. The absorber and scalar terms are bounded there as well.

The forward estimate gives injectivity. It also makes any sequence with convergent images Cauchy in $H^{sG(h)}$; closedness on the maximal graph domain then gives closed range. Under the extended $L^2$ pairing, a functional annihilating the range is represented by some $v\in H^{-sG(h)}$. Testing against smooth forms gives $P_\delta(z)^*v=0$ distributionally. In particular $h\mathbf P^*v=-iQ_\delta^*v+\overline z v\in H^{-sG(h)}$, so $v$ belongs to $\mathcal D_{-sG(h)}$. The adjoint estimate gives $v=0$. Hence the closed range is the whole space, and the forward estimate gives the asserted inverse bound.

## Depends on

- [Faure–Sjöstrand anisotropic Sobolev spaces](anisotropic-sobolev-space-faure-sjostrand.md)

## Proof depends on

- [Duality and compact inclusions of anisotropic Sobolev spaces](dual-anisotropic-sobolev-pairing.md)
- [Microlocal radial source estimate at the stable conormal bundle](microlocal-radial-source-estimate.md)
- [Microlocal radial sink estimate at the unstable conormal bundle](microlocal-radial-sink-estimate.md)
- [Global microlocal propagation estimate along Anosov bicharacteristics](propagation-along-anosov-bicharacteristics.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290). In [arXiv:1306.4203v4](https://arxiv.org/abs/1306.4203v4), see §2.3, pp. 8–10, Propositions 2.4–2.7; §3.1, pp. 11–12, equations (3.1)–(3.3); §3.3, pp. 14–17, equations (3.8)–(3.9) and Proposition 3.4, especially (3.10)–(3.17); and §3.4, p. 17, for fixed-$h$ smoothing and the spectral window.
