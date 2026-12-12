# Microlocal radial source estimate at the stable conormal bundle

Near the radial source $L_+ = S^*E_s^*$ of an Anosov flow lift generator $\mathbf{P} = -i \mathcal{L}_X$, above a threshold regularity $s > s_0(\operatorname{Im}\lambda)$ any distribution that is microlocally $H^{s_1}$ near $L_+$ for some $s_1 > s_0(\operatorname{Im}\lambda)$ gains full microlocal $H^s$ regularity from $(\mathbf{P} - \lambda)u$, without incoming control.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{E} \to M$ be a smooth Hermitian vector bundle equipped with a smooth one-parameter group of bundle-automorphism pullbacks $\varphi_{-t}^* : C^\infty(M; \mathcal{E}) \to C^\infty(M; \mathcal{E})$ covering $\varphi_t$, and let $\mathbf{P} = -i \mathcal{L}_X := i \left.\frac{d}{dt}\right|_{t=0} \varphi_{-t}^*$ be its infinitesimal generator (a first-order differential operator with scalar principal symbol $p(x, \xi) = \langle \xi, X(x) \rangle \mathrm{id}_{\mathcal{E}}$). Let $L_+ = S^*E_s^*$ be the radial source of $H_p$ on $S^*M$.

**Theorem (Radial source estimate).** There exists a real threshold $s_0 = s_0(\mathbf{P}, \operatorname{Im}\lambda)$ (depending linearly on $-\operatorname{Im}\lambda$ and on the subprincipal symbol of $\mathbf{P}$ at $L_+$) with the following property. For every $s > s_0$, every $s_1 \in (s_0, s]$, and every $N > 0$, there exist $0$-th order pseudodifferential operators $A, B_1 \in \Psi^0(M; \mathcal{E})$ elliptic on $L_+$ (with $\mathrm{WF}'(A)$ inside a small conic neighborhood of $L_+$ where $B_1$ is elliptic) and $B \in \Psi^0(M; \mathcal{E})$ elliptic on $\mathrm{WF}'(A)$ such that for every $u \in \mathcal{D}'(M; \mathcal{E})$ satisfying $B_1 u \in H^{s_1}(M; \mathcal{E})$ and $B(\mathbf{P} - \lambda)u \in H^s(M; \mathcal{E})$, one has $A u \in H^s(M; \mathcal{E})$ and

$$
\|A u\|_{H^s} \le C \|B (\mathbf{P} - \lambda) u\|_{H^s} + C \|u\|_{H^{-N}}
$$

for a constant $C > 0$ independent of $u$ and uniform for $\lambda$ in compact subsets of $\{\lambda \in \mathbb{C} : s_1 > s_0(\mathbf{P}, \operatorname{Im}\lambda)\}$.

## Expansion

A complete expansion of the radial source estimate relies on foundational pseudodifferential calculus not yet in the base graph:

- **Pseudodifferential calculus on closed manifolds:** $\Psi^m(M; \mathcal{E})$, composition, formal adjoints, microlocal operator wavefront set $\mathrm{WF}'$, elliptic sets, and sharp Gårding inequality.
- **Positive commutator construction near $L_+$:** construct a $0$-th order weight symbol $a$ supported near $L_+$ with $H_p a \le 0$ and compute the principal symbol of the commutator $i[\mathbf{P}, \mathrm{Op}(a^2 \langle \xi \rangle^{2s})]$, showing positivity when $s > s_0(\mathbf{P}, \operatorname{Im}\lambda)$.
- **Regularization argument:** insert a smoothing family $\langle \varepsilon \xi \rangle^{-1}$ ($\varepsilon \to 0^+$) using the a priori regularity $B_1 u \in H^{s_1}$ ($s_1 > s_0$) to justify integration by parts and pass to $\varepsilon = 0$.

## Depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)
- [Hörmander's wavefront set](../../../distributions/wavefront-sets/hormander-wavefront-set.md)

## Proof depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)
- [Hörmander's wavefront set](../../../distributions/wavefront-sets/hormander-wavefront-set.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, Proposition 2.6, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, AMS, 2019, Theorem E.52, [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
