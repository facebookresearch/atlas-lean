# Microlocal radial sink estimate at the unstable conormal bundle

Near the radial sink $L_- = S^*E_u^*$ of an Anosov flow lift generator $\mathbf{P} = -i \mathcal{L}_X$, below a negative threshold regularity $s < s_0'(\operatorname{Im}\lambda)$ microlocal $H^s$ control on a punctured conic shell around $L_-$ propagates directly into $L_-$.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{E} \to M$ be a smooth Hermitian vector bundle equipped with a smooth flow lift $\varphi_{-t}^*$ covering $\varphi_t$, and let $\mathbf{P} = -i \mathcal{L}_X$ be its infinitesimal generator with scalar principal symbol $p(x, \xi) = \langle \xi, X(x) \rangle \mathrm{id}_{\mathcal{E}}$. Let $L_- = S^*E_u^*$ be the radial sink of $H_p$ on $S^*M$.

**Theorem (Radial sink estimate).** There exists a real threshold $s_0' = s_0'(\mathbf{P}, \operatorname{Im}\lambda)$ (decreasing linearly as $\operatorname{Im}\lambda \to -\infty$) with the following property. For every $s < s_0'$ and every $N > 0$, there exist $A, B, B_1 \in \Psi^0(M; \mathcal{E})$ such that $A$ and $B$ are elliptic on $L_-$, $\mathrm{WF}'(B_1) \cap L_- = \emptyset$, every backward $H_p$-trajectory from $\mathrm{WF}'(A) \setminus L_-$ enters the elliptic set of $B_1$ while staying in the elliptic set of $B$, and for every $u \in \mathcal{D}'(M; \mathcal{E})$ with $B_1 u \in H^s$ and $B(\mathbf{P} - \lambda) u \in H^s$, one has $A u \in H^s$ and

$$
\|A u\|_{H^s} \le C \|B_1 u\|_{H^s} + C \|B (\mathbf{P} - \lambda) u\|_{H^s} + C \|u\|_{H^{-N}}
$$

for a constant $C > 0$ independent of $u$ and uniform for $\lambda$ in compact subsets of $\{\lambda \in \mathbb{C} : s < s_0'(\mathbf{P}, \operatorname{Im}\lambda)\}$.

## Expansion

- **Pseudodifferential calculus on closed manifolds:** Here $\mathrm{WF}'(A)$ is the cosphere image of the full-symbol microsupport of $A$. The remaining prerequisites are the global construction of $\Psi^m(M;\mathcal E)$, including compatibility under changes of chart and frame, composition, formal adjoints, elliptic sets, and the sharp Gårding inequality.
- **Positive commutator near $L_-$:** Forward fiber growth gives a homogeneous weight, and the regularized cutoff has a symbol sign defect supported away from the sink. The classical proof still requires quantizing the cutoff, placing the defect inside the punctured shell $\mathrm{Ell}(B_1)$ with the required backward trajectories staying in $\mathrm{Ell}(B)$, and controlling the lower-order terms of $\mathbf P-\lambda$ to obtain the threshold $s<s_0'(\mathbf P,\operatorname{Im}\lambda)$ and uniformity on compact spectral subsets.
- **Regularization and passage to the limit:** The symbol inequality is uniform in the regularizing parameter. The operator argument must still justify the regularized commutator pairing and estimates for distributional data without assuming higher regularity at $L_-$, then pass to the limit and obtain the stated $H^s$ estimate with the $H^{-N}$ remainder.

## Depends on


- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)
- [Hörmander's wavefront set](../../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [Microsupport of a bundle pseudodifferential operator](pseudodifferential-operator-microsupport.md)

## Proof depends on


- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)
- [Hörmander's wavefront set](../../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [A growing homogeneous fiber weight near a radial sink](radial-sink-growing-fiber-weight.md)
- [Uniform sign bound for a regularized radial sink commutant symbol](radial-sink-regularized-symbol-sign.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, Proposition 2.7, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, AMS, 2019, Theorem E.54, [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
