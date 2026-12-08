# Strict subadditivity forbids three-wave resonance in deep-water gravity waves

For any power-law dispersion relation $\omega(k) = c|k|^\alpha$ with $c > 0$ and $0 < \alpha < 1$, in particular deep-water gravity waves $\omega(k) = \sqrt{g|k|}$, strict subadditivity implies $\omega(k_1) + \omega(k_2) > \omega(k_1 + k_2)$ for all nonzero $k_1, k_2$, so no nontrivial three-wave resonance exists.

**Theorem.** Let $d \ge 1$, $c > 0$, and $0 < \alpha < 1$, and set $\omega(k) = c|k|^\alpha$ for $k \in \mathbb{R}^d \setminus \{0\}$ (with Euclidean norm $|\cdot|$). Then for all $k_1, k_2 \in \mathbb{R}^d \setminus \{0\}$ with $k_1 + k_2 \ne 0$,

$$
\omega(k_1) + \omega(k_2) > c(|k_1| + |k_2|)^\alpha \ge \omega(k_1 + k_2).
$$

Consequently, the three-wave resonant manifold $\mathcal{R}_3(\omega)$ is empty: the system $k_1 + k_2 = k_3$, $\omega(k_1) + \omega(k_2) = \omega(k_3)$ has no solution in $(\mathbb{R}^d \setminus \{0\})^3$.

In particular, for deep-water surface gravity waves ($c = \sqrt{g} > 0$, $\alpha = 1/2$), squaring yields

$$
\left(\sqrt{|k_1|} + \sqrt{|k_2|}\right)^2 = |k_1| + |k_2| + 2\sqrt{|k_1||k_2|} > |k_1| + |k_2| \ge |k_1 + k_2|
$$

since $2\sqrt{|k_1||k_2|} > 0$, giving $\sqrt{|k_1|} + \sqrt{|k_2|} > \sqrt{|k_1| + |k_2|} \ge \sqrt{|k_1 + k_2|}$. For general $0 < \alpha < 1$, writing $s = |k_1|/(|k_1|+|k_2|) \in (0, 1)$ gives $s^\alpha + (1-s)^\alpha > s + (1-s) = 1$, which scales by $c(|k_1|+|k_2|)^\alpha$ and combines with the triangle inequality $|k_1 + k_2| \le |k_1| + |k_2|$.

## Depends on

- [Three-wave and four-wave resonant manifolds](three-wave-and-four-wave-resonant-manifolds.md)
- [Deep-water gravity-wave dispersion limit](deep-water-gravity-wave-dispersion-limit.md)

## Proof depends on

- [Three-wave and four-wave resonant manifolds](three-wave-and-four-wave-resonant-manifolds.md)
- [Deep-water gravity-wave dispersion limit](deep-water-gravity-wave-dispersion-limit.md)

## Sources

- O. M. Phillips, *On the dynamics of unsteady gravity waves of finite amplitude. Part 1. The elementary interactions*, J. Fluid Mech. 9(2) (1960), 193–217, Section 3, pp. 199–201, [DOI:10.1017/s0022112060001043](https://doi.org/10.1017/s0022112060001043).
- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer-Verlag (1992), Section 1.3.1, pp. 31–34, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
