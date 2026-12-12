# Berkovich affine line and projective line

The Berkovich affine line $\mathbb{A}_K^{1,\mathrm{an}}$ is the space of multiplicative seminorms on $K[T]$ extending $|\cdot|$, and the Berkovich projective line $\mathbb{P}_K^{1,\mathrm{an}}$ is its one-point compactification obtained by gluing two unit disks.

Let $(K, |\cdot|)$ be a complete non-Archimedean valued field. The **Berkovich affine line** $\mathbb{A}_K^{1,\mathrm{an}} = (\operatorname{Spec} K[T])^{\mathrm{an}}$ is the increasing union of closed Berkovich disks $\mathcal{M}(K\{r^{-1} T\})$ over $r > 0$. The **Berkovich projective line** $\mathbb{P}_K^{1,\mathrm{an}} = (\mathbb{P}_K^1)^{\mathrm{an}}$ is obtained by gluing two copies of $\mathbb{A}_K^{1,\mathrm{an}}$ along $\mathbb{G}_{m,K}^{\mathrm{an}}$ via $T \mapsto T^{-1}$, equivalently the one-point compactification $\mathbb{A}_K^{1,\mathrm{an}} \cup \{\infty\}$.

For any center $a \in K$ and radius $r \ge 0$, Taylor expansion around $a$ defines a multiplicative seminorm $\zeta_{a, r} \in \mathbb{A}_K^{1,\mathrm{an}}$ on $K[T]$ by

$$\left| \sum_{j=0}^d c_j (T - a)^j \right|_{\zeta_{a, r}} = \max_{0 \le j \le d} |c_j| r^j.$$

When $K$ is algebraically closed and nontrivially valued, $|f|_{\zeta_{a, r}}$ equals the supremum seminorm $\sup_{z \in D(a, r)} |f(z)|$ on the closed disk $D(a, r) = \{z \in K : |z - a| \le r\}$. For $r = 0$, $\zeta_{a, 0}$ is the classical evaluation seminorm $|f|_{\zeta_{a, 0}} = |f(a)|$. For $a = 0$ and $r = 1$, $\zeta_{0, 1}$ is the **Gauss point** of $\mathbb{P}_K^{1,\mathrm{an}}$, satisfying $|\sum_j c_j T^j|_{\zeta_{0,1}} = \max_j |c_j|$.

## Depends on

- [Tate algebra and generalized polyradius Gauss norm](tate-algebra-and-gauss-norm.md)
- [Berkovich analytification of a scheme of locally finite type](berkovich-analytification-of-schemes.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.4.4 (pp. 19–20) and Section 4.2 (pp. 74–76).
- Matthew Baker and Robert Rumely, *Potential Theory and Dynamics on the Berkovich Projective Line*, Mathematical Surveys and Monographs 159, American Mathematical Society, 2010 ([doi:10.1090/surv/159](https://doi.org/10.1090/surv/159)), Sections 1.2 and 2.1, pp. 4–7 and 27–31.
