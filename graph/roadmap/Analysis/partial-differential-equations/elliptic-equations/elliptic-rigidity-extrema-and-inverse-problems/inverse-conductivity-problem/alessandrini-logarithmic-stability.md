# Alessandrini's logarithmic stability estimate for Calderón's problem

For conductivities in a bounded Sobolev ball $H^s(\Omega)$ ($s > d/2 + 2$) on a smooth domain $\Omega \subset \mathbb{R}^d$ ($d \ge 3$), the inverse map $\Lambda_\gamma \mapsto \gamma$ is globally stable with a logarithmic modulus of continuity $|\log \|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\||^{-\sigma}$.

**Theorem (Alessandrini, 1988).** Let $d \ge 3$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with smooth ($C^\infty$) boundary, and fix $s > d/2 + 2$, $\lambda \ge 1$, and $E > 0$. Suppose $\gamma_1, \gamma_2 \in H^s(\Omega)$ satisfy $\lambda^{-1} \le \gamma_j(x) \le \lambda$ on $\Omega$ and $\|\gamma_j\|_{H^s(\Omega)} \le E$ ($j = 1, 2$). Then there exist constants $C > 0$ and $\sigma \in (0, 1)$, depending only on $\Omega, d, s, \lambda, E$, such that

$$
\|\gamma_1 - \gamma_2\|_{L^\infty(\Omega)} \le C\, \omega\bigl(\|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\|_{H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)}\bigr),
$$

where $\omega(t) := |\log t|^{-\sigma}$ for $0 < t < e^{-1}$, $\omega(0) := 0$, and $\omega(t) := 1$ for $t \ge e^{-1}$.

## Expansion

Here $H^s(\Omega)$ carries the restriction norm from $H^s(\mathbb R^d)$. Write $t$ for the operator norm in the theorem and $q_j = \gamma_j^{-1/2}\Delta(\gamma_j^{1/2})$ for the Liouville potentials. The following estimates are needed uniformly over the stated Sobolev ball:

- Hölder stability of the boundary values and outward normal derivatives,

    $$
    \|\gamma_1 - \gamma_2\|_{L^\infty(\partial\Omega)} + \|\partial_\nu(\gamma_1 - \gamma_2)\|_{L^\infty(\partial\Omega)} \le C t^\theta \qquad (\theta>0),
    $$

    and Hölder control of $\|\Lambda_{q_1}-\Lambda_{q_2}\|$ in terms of $t$.
- Logarithmic stability of $q_1-q_2$ in $H^{-1}(\Omega)$ in terms of $t$.
- An elliptic interpolation estimate controlling $\|\gamma_1-\gamma_2\|_{L^\infty(\Omega)}$ by the potential and boundary errors.

## Depends on

- [Smooth boundary of an open set in $\mathbb R^d$](../../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [The ambient Fourier Sobolev space $H^s(\mathbb R^d)$](../../../../function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)
- [The $L^\infty$ norm as an essential supremum](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Operator norm of a bounded linear map](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)

## Proof depends on

- [Continuous embedding of $H^s(\mathbb R^d)$ into $C_\infty^2(\mathbb R^d)$ for $s>d/2+2$](../../../../function-spaces/fourier-sobolev-spaces/embedding-into-classical-functions-vanishing-at-infinity.md)
- [Liouville reduction and the transformation of the Dirichlet-to-Neumann map](liouville-reduction-to-schrodinger.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [Boundary determination of conductivity and normal derivatives](boundary-determination-of-conductivity.md)
- [Existence and asymptotics of Sylvester–Uhlmann CGO solutions](complex-geometrical-optics-solutions.md)
- [Schrödinger Dirichlet-to-Neumann map and Alessandrini identity](schrodinger-dtn-map-and-alessandrini.md)
- [Operator norm bound for a bilinear pairing](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-bound-for-a-bilinear-map/evaluating-in-two-slots-costs-the-product-of-the.md)
- [Agreement of the Fourier integral and the $L^2$ transform on $L^1\cap L^2$ in arbitrary dimension](../../../../function-spaces/fourier-sobolev-spaces/l1-cap-l2-agreement-in-arbitrary-dimension.md)
- [Plancherel's inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [The dual Sobolev norm on $H^{-1}(\Omega)$](../../../../function-spaces/sobolev-spaces-and-variational-foundations/dual-sobolev-space-h-minus-one.md)

## Sources

- G. Alessandrini, [*Stable determination of conductivity by boundary measurements*](https://doi.org/10.1080/00036818808839730), Appl. Anal. 27(1–3) (1988), 153–172: Theorem 1.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 4, Theorem 4.1.
