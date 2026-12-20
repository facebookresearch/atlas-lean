# Microlocal radial source estimate at the stable conormal bundle

Near the radial source $L_+ = S^*E_s^*$ of an Anosov flow lift generator $\mathbf{P} = -i \mathcal{L}_X$, above a threshold regularity $s > s_0(\operatorname{Im}\lambda)$ any distribution that is microlocally $H^{s_1}$ near $L_+$ for some $s_1 > s_0(\operatorname{Im}\lambda)$ gains full microlocal $H^s$ regularity from $(\mathbf{P} - \lambda)u$, without incoming control.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{E} \to M$ be a smooth Hermitian vector bundle equipped with a smooth one-parameter group of bundle-automorphism pullbacks $\varphi_{-t}^* : C^\infty(M; \mathcal{E}) \to C^\infty(M; \mathcal{E})$ covering $\varphi_t$, and let $\mathbf{P} = -i \mathcal{L}_X := i \left.\frac{d}{dt}\right|_{t=0} \varphi_{-t}^*$ be its infinitesimal generator (a first-order differential operator with scalar principal symbol $p(x, \xi) = \langle \xi, X(x) \rangle \mathrm{id}_{\mathcal{E}}$). Let $L_+ = S^*E_s^*$ be the radial source of $H_p$ on $S^*M$.

**Theorem (Radial source estimate).** There exists a real threshold $s_0 = s_0(\mathbf{P}, \operatorname{Im}\lambda)$ with the following property. For every $s > s_0$, every $s_1 \in (s_0, s]$, and every $N > 0$, there exist $0$-th order pseudodifferential operators $A, B_1 \in \Psi^0(M; \mathcal{E})$ elliptic on $L_+$ (with $\mathrm{WF}'(A)$ inside a small conic neighborhood of $L_+$ where $B_1$ is elliptic) and $B \in \Psi^0(M; \mathcal{E})$ elliptic on $\mathrm{WF}'(A)$ such that for every $u \in \mathcal{D}'(M; \mathcal{E})$ satisfying $B_1 u \in H^{s_1}(M; \mathcal{E})$ and $B(\mathbf{P} - \lambda)u \in H^s(M; \mathcal{E})$, one has $A u \in H^s(M; \mathcal{E})$ and

$$
\|A u\|_{H^s} \le C \|B (\mathbf{P} - \lambda) u\|_{H^s} + C \|u\|_{H^{-N}}
$$

for a constant $C > 0$ independent of $u$.

## Expansion

A full expansion requires the following estimates:

- **Bundle calculus.** Sobolev bounds for cutoffs on $\mathcal{E}$ and a sharp Gårding inequality for the bundle commutator, uniform in the regularization parameter.
- **Radial source.** Backward attraction and exponential fiber growth in a conic neighborhood of $E_s^* \setminus 0$, and a positive commutator estimate for $s > s_0$ without an incoming term.
- **Regularity gain at fixed $\lambda$.** The $H^s$ bound for $Au$ with an $H^{-N}$ remainder when $B(\mathbf{P}-\lambda)u \in H^s$ and $B_1u \in H^{s_1}$, even for $s_0 < s_1 < s$. This gain is distinct from both a semiclassical estimate with an $O(h^\infty)$ remainder as $h \to 0$ and an a priori estimate assuming $u \in H^s_{\mathrm{loc}}$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)
- [Characteristic set and elliptic pseudodifferential symbols](../../elliptic-pseudodifferential-operators/characteristic-set-and-elliptic-symbols.md)
- [Hörmander's wavefront set](../../../distributions/wavefront-sets/hormander-wavefront-set.md)

## Proof depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)
- [Homogeneous cutoff and weight at a radial source](radial-source-cutoff-and-weight.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)
- [Composition symbol expansion and Poisson bracket commutator](../../pseudodifferential-calculus/composition-symbol-expansion.md)
- [Formal-adjoint symbol expansion for pseudodifferential operators](../../pseudodifferential-calculus/formal-adjoint-symbol-expansion.md)
- [Sobolev mapping property of pseudodifferential operators](../../pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md)
- [Elliptic parametrix construction](../../elliptic-pseudodifferential-operators/elliptic-parametrix-construction.md)
- [Sharp Gårding inequality](../../pseudodifferential-calculus/sharp-garding-inequality.md)
- [Positive-commutator microlocal Sobolev propagation estimate](../../fourier-integral-operators/positive-commutator-microlocal-energy-estimate.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, [arXiv:1306.4203v4](https://arxiv.org/pdf/1306.4203v4), §2.3, Propositions 2.4–2.6 (semiclassical source estimate in Proposition 2.6) and (2.12)–(2.14), §3.1, (3.2), §C.1, (C.1)–(C.2), and §C.3, Lemma C.1 and proofs of Propositions 2.5–2.6, pp. 32–36 (not read; unverified).
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, AMS, 2019, [authors' version 1.0, August 19, 2022](https://math.mit.edu/~dyatlov/res/res_final.pdf), Theorem E.52 (a priori estimate) and Remark 5, p. 590, and Exercise E.35 (regularity gain), pp. 618–619 (not read; unverified).
