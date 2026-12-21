# Failure of Hodge symmetry and Kähler properties on Hopf surfaces

Every primary Hopf surface $H_\lambda$ ($|\lambda| > 1$) is a compact complex manifold admitting no Kähler metric, on which both Hodge symmetry ($h^{1,0} = 0 \ne 1 = h^{0,1}$) and the evenness of odd Betti numbers ($b_1 = 1$) fail, demonstrating that the Kähler hypothesis in the Hodge decomposition theorem cannot be dropped.

Let $H_\lambda = (\mathbb{C}^2 \setminus \{0\}) / \langle \lambda \rangle$ ($|\lambda| > 1$) be a primary Hopf surface. Although $H_\lambda$ is a smooth compact connected complex surface admitting Hermitian metrics (for example, the locally conformally flat metric $\|z\|^{-2}(|dz_1|^2 + |dz_2|^2)$ whose fundamental form $\omega_0 = \frac{i}{2}\|z\|^{-2}(dz_1 \wedge d\bar z_1 + dz_2 \wedge d\bar z_2)$ satisfies $d\omega_0 \ne 0$):

1. **Non-existence of a Kähler metric.** Because $b_2(H_\lambda) = 0$, every closed real $2$-form $\omega$ on $H_\lambda$ is $d$-exact ($\omega = d\theta$), so by Stokes's theorem $\int_{H_\lambda} \omega^2 = \int_{H_\lambda} d(\theta \wedge \omega) = 0$. Since the volume $\frac{1}{2}\int_{H_\lambda} \omega^2$ of any Kähler metric on a compact complex surface is strictly positive, $H_\lambda$ admits no Kähler metric (and no symplectic structure).
2. **Failure of evenness of odd Betti numbers.** $b_1(H_\lambda) = b_3(H_\lambda) = 1$ is odd, violating the Kähler parity theorem $b_{2m+1} \in 2\mathbb{Z}$.
3. **Failure of Hodge symmetry and conjugation invariance.** The Dolbeault cohomology violates Hodge symmetry in degrees $1$ and $3$:

$$h^{1,0}(H_\lambda) = 0 \ne 1 = h^{0,1}(H_\lambda), \qquad h^{2,1}(H_\lambda) = 1 \ne 0 = h^{1,2}(H_\lambda).$$

Consequently, $H^1(H_\lambda, \mathbb{C}) \cong \mathbb{C}$ cannot carry a pure Hodge structure of weight $1$ compatible with complex conjugation.
4. **Failure of the $\partial\bar\partial$-lemma.** The real $d$-closed $(1,1)$-form $\beta = i\partial\bar\partial \log\|z\|^2$ is globally well defined and $d$-exact on $H_\lambda$ (since $\beta = d(i\bar\partial \log\|z\|^2) = d(i\eta)$ with $\eta$ global on $H_\lambda$), yet $\beta$ is not $\partial\bar\partial$-exact on $H_\lambda$: if $\beta = i\partial\bar\partial f$ for a global real function $f \in C^\infty(H_\lambda, \mathbb{R})$, then $u = \pi^* f - \log\|z\|^2$ would be pluriharmonic on the simply connected domain $\mathbb{C}^2 \setminus \{0\}$, hence $u = \operatorname{Re}(F)$ for a holomorphic function $F$ on $\mathbb{C}^2 \setminus \{0\}$ extending holomorphically across $0 \in \mathbb{C}^2$ by Hartogs's theorem, contradicting $u(\lambda^m z) = u(z) - 2m\log|\lambda| \to +\infty$ as $m \to -\infty$. Moreover, $\beta$ is nonzero at every point because the restriction of $\log\|z\|^2$ to complex lines not through $0$ is strictly subharmonic. Thus $H_\lambda$ is a sharp witness that $d\omega = 0$ is indispensable for Hodge symmetry, odd-Betti parity, and the $\partial\bar\partial$-lemma.

## Depends on

- [Dolbeault cohomology and Hodge diamond of a primary Hopf surface](dolbeault-cohomology-of-a-hopf-surface.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)

## Proof depends on

- [Dolbeault cohomology and Hodge diamond of a primary Hopf surface](dolbeault-cohomology-of-a-hopf-surface.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)

## Sources

- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.1, Example 3.1.18 and §3.2, Example 3.2.16.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §6.1.3, Remark 6.13.
- W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, [*Compact Complex Surfaces*](https://doi.org/10.1007/978-3-642-57739-0), 2nd ed., Ergebnisse der Mathematik 4, Springer, 2004, Ch. IV, §2 and Ch. V, §18.
