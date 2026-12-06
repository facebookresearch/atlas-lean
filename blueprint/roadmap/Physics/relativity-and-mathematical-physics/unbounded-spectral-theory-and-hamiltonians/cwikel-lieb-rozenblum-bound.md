# Cwikel–Lieb–Rozenblum bound on negative eigenvalues

In dimensions $d \ge 3$, the number of strictly negative eigenvalues of $-\Delta + V$ on $L^2(\mathbb{R}^d)$ is bounded by $L_{0, d} \int_{\mathbb{R}^d} V_-(x)^{d/2}\,dx$, matching the semiclassical phase-space volume up to a dimension-dependent constant.

Let $d \ge 3$ and let $V : \mathbb{R}^d \to \mathbb{R}$ be measurable with $V_- = \max(-V, 0) \in L^{d/2}(\mathbb{R}^d)$ and $V_+ \in L^1_{\mathrm{loc}}(\mathbb{R}^d)$. Let $H = -\Delta + V$ be the self-adjoint Schrödinger operator on $L^2(\mathbb{R}^d)$ defined via its closed semibounded quadratic form, and let $N_-(H)$ denote the number of strictly negative eigenvalues of $H$ counted with multiplicity (i.e. $\operatorname{rank} E_H((-\infty, 0))$).

**Theorem (Cwikel–Lieb–Rozenblum).** For every dimension $d \ge 3$, there exists a finite universal constant $L_{0, d} > 0$, independent of $V$, such that

$$
N_-(-\Delta + V) \le L_{0, d} \int_{\mathbb{R}^d} V_-(x)^{d/2}\,dx.
$$

The bound is the critical $\gamma = 0$ endpoint of the Lieb–Thirring family and fails in dimensions $d = 1, 2$, where any nonzero nonpositive potential $V \in C_c^\infty(\mathbb{R}^d)$ produces at least one negative bound state regardless of how small $\|V_-\|_{L^{d/2}}$ is. Lieb's path-integral proof via the Birman–Schwinger operator and the heat kernel $e^{t\Delta}$ gives $L_{0, 3} \le 6.86924\, L^{\mathrm{cl}}_{0, 3} \approx 0.1160$ in dimension $d = 3$ (compared with the semiclassical constant $L^{\mathrm{cl}}_{0, 3} = (6\pi^2)^{-1} \approx 0.01689$).

## Depends on

- [Representation of a densely defined closed nonnegative form](../../../Analysis/operator-theory/spectral-theory/closed-nonnegative-form-representation.md)

## Proof depends on

- [Trace-class operators on an arbitrary Hilbert space](../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)

## Sources

- M. Cwikel, "Weak type estimates for singular values and the number of bound states of Schrödinger operators", *Annals of Mathematics* 106 (1977), 93–100. https://doi.org/10.2307/1971160.
- E. H. Lieb, "Bounds on the eigenvalues of the Laplace and Schroedinger operators", *Bulletin of the American Mathematical Society* 82 (1976), 751–753. https://doi.org/10.1090/S0002-9904-1976-14149-3.
- E. H. Lieb, "The number of bound states of one-body Schroedinger operators and the Weyl problem", *Proceedings of Symposia in Pure Mathematics* 36 (1980), 241–252. https://doi.org/10.1090/pspum/036/573436.
- R. L. Frank, A. Laptev and T. Weidl, *Schrödinger Operators: Eigenvalues and Lieb–Thirring Inequalities*, Cambridge Studies in Advanced Mathematics 200, Cambridge University Press, 2022. https://doi.org/10.1017/9781009218436, Chapter 4, §4.5 (the Cwikel–Lieb–Rozenblum inequality).
- G. V. Rozenblum, "Distribution of the discrete spectrum of singular differential operators", *Doklady Akademii Nauk SSSR* 202 (1972), 1012–1015; English translation in *Soviet Mathematics Doklady* 13 (1972), 245–249 (the announcement).
- G. V. Rozenblum, "Distribution of the discrete spectrum of singular differential operators", *Izvestiya Vysshikh Uchebnykh Zavedenii. Matematika* 1976, no. 1, 75–86 (the detailed paper).
- R. L. Frank, "The Lieb–Thirring inequalities: recent results and open problems", arXiv:2007.09326v1, §4.5, p. 19 (Lieb's bound $L_{0,3} \le 6.86924\, L^{\mathrm{cl}}_{0,3}$).
