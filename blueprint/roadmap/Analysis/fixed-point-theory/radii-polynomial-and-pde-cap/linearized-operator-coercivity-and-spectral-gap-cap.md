# Computer-assisted coercivity and spectral gap of linearized PDE operators

Decomposing an m-dissipative linearized PDE operator $\mathcal{L} = \mathcal{L}_{\mathrm{loc}} + \mathcal{K}$ across $V_N$ and $V_N^\perp$ certifies a global coercivity gap $c_0 > 0$, bounded invertibility $\|\mathcal{L}^{-1}\| \le c_0^{-1}$, and exponential semigroup decay from finite-matrix, tail, cross-term, and finite-rank bounds.

**Theorem.** Let $(H, \langle \cdot, \cdot \rangle_H)$ be a real Hilbert space, let $\mathcal{L} = \mathcal{L}_{\mathrm{loc}} + \mathcal{K} : D(\mathcal{L}) \subseteq H \to H$ be a densely defined closed linear operator decomposed into a local (differential/damping) operator $\mathcal{L}_{\mathrm{loc}}$ and a bounded nonlocal operator $\mathcal{K} \in \mathcal{B}(H)$, and let $V_N \subset D(\mathcal{L})$ be a finite-dimensional subspace with orthogonal projection $P_N : H \to V_N$ and complement projection $Q_N := I - P_N$ mapping $D(\mathcal{L})$ into $D(\mathcal{L})$. Assume:

1. **Finite-rank nonlocal approximation supported on $V_N$:** There exists $\mathcal{K}_N = P_N \mathcal{K}_N P_N$ and $\delta_K \ge 0$ such that $\|(\mathcal{K} - \mathcal{K}_N) v\|_H \le \delta_K \|v\|_H$ for all $v \in H$.
2. **Block quadratic lower bounds:** There exist constants $\mu_N, \lambda_\perp \in \mathbb{R}$ and $\gamma \ge 0$ such that for all $v_N \in V_N$ and $v_\perp \in V_N^\perp \cap D(\mathcal{L})$,
   - $\langle -(\mathcal{L}_{\mathrm{loc}} + \mathcal{K}_N) v_N, v_N \rangle_H \ge \mu_N \|v_N\|_H^2$ (verified on a finite matrix via interval arithmetic),
   - $\langle -\mathcal{L}_{\mathrm{loc}} v_\perp, v_\perp \rangle_H \ge \lambda_\perp \|v_\perp\|_H^2$ (analytic damping on $V_N^\perp$), and
   - $|\langle -\mathcal{L}_{\mathrm{loc}} v_N, v_\perp \rangle_H + \langle -\mathcal{L}_{\mathrm{loc}} v_\perp, v_N \rangle_H| \le 2 \gamma \|v_N\|_H \|v_\perp\|_H$ (with $\gamma = 0$ whenever $V_N$ reduces the symmetric part of $\mathcal{L}_{\mathrm{loc}}$).
3. **Positive $2 \times 2$ block gap:**

$$
c_0 := \frac{\mu_N + \lambda_\perp - \sqrt{(\mu_N - \lambda_\perp)^2 + 4\gamma^2}}{2} - \delta_K > 0.
$$

Then:

- **Global coercivity:** For every $v = v_N + v_\perp \in D(\mathcal{L})$,

$$
\langle -\mathcal{L} v, v \rangle_H \ge \mu_N \|v_N\|_H^2 - 2\gamma \|v_N\|_H \|v_\perp\|_H + \lambda_\perp \|v_\perp\|_H^2 - \delta_K \|v\|_H^2 \ge c_0 \|v\|_H^2.
$$

- **Bounded invertibility and exponential decay:** If in addition $\mathcal{L}$ is m-dissipative (so that $\lambda I - \mathcal{L}$ is surjective for some $\lambda > 0$), then $\mathcal{L} : D(\mathcal{L}) \to H$ is boundedly invertible with $\|\mathcal{L}^{-1}\|_{\mathcal{B}(H)} \le c_0^{-1}$, and by the Lumer–Phillips theorem $\mathcal{L}$ generates a $C_0$-semigroup obeying $\|e^{\tau \mathcal{L}} v\|_H \le e^{-c_0 \tau} \|v\|_H$ for all $\tau \ge 0$ and $v \in H$.

## Depends on

- [Finite-truncation projection and tail operator bounds for PDE operators](finite-truncation-projection-and-tail-operator-bounds.md)
- [Interval-arithmetic certification of the radii polynomial condition](interval-arithmetic-radii-polynomial-certification.md)

## Proof depends on

- [Finite-truncation projection and tail operator bounds for PDE operators](finite-truncation-projection-and-tail-operator-bounds.md)
- [Interval-arithmetic certification of the radii polynomial condition](interval-arithmetic-radii-polynomial-certification.md)

## Sources

- J. Chen, T. Y. Hou, and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations*, Ann. PDE 8(2) (2022), Article 24, Sections 2–3, [DOI:10.1007/s40818-022-00140-7](https://doi.org/10.1007/s40818-022-00140-7).
- M. Plum, *Computer-assisted enclosure methods for elliptic differential equations*, Linear Algebra Appl. 324(1–3) (2001), 147–187, Section 2, [DOI:10.1016/s0024-3795(00)00232-9](https://doi.org/10.1016/s0024-3795(00)00232-9).
