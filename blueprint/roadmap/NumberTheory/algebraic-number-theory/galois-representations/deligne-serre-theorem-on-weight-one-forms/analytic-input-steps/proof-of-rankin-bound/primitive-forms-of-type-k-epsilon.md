# Primitive forms of type (k, ε) on Γ₀(N)

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 1$ an integer with $\varepsilon(-1) = (-1)^k$.
Write $S_k(N, \varepsilon)$ for the space of cusp forms of [type $(k, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md) and
$f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i z}$, for their $q$-expansions.

If $M$ divides $N$, $\varepsilon$ can be defined mod $M$, that is, $\varepsilon(d) = \varepsilon_M(d \bmod M)$ for a
Dirichlet character $\varepsilon_M$ mod $M$, and $d$ divides $N/M$, then $g \mapsto g(dz)$ maps $S_k(M, \varepsilon_M)$ into
$S_k(N, \varepsilon)$. The space of old forms
$S_k(N, \varepsilon)^{\mathrm{old}}$ is spanned by the $g(dz)$ for all such $M \ne N$, $g$ and $d$, and the space of new forms
$S_k(N, \varepsilon)^{\mathrm{new}}$ is its orthogonal complement for the Petersson inner product

$$\langle f, g \rangle = \int_D f(z)\, \overline{g(z)}\, y^k \, \frac{dx\, dy}{y^2},$$

where $z = x + iy$ and $D$ is a fundamental domain for $\Gamma_0(N)$ in the upper half-plane; the same integral over a
fundamental domain for $\Gamma_1(N)$ is a positive multiple of it on $S_k(N, \varepsilon)$, with the same orthogonal complement.

A **primitive form** (normalized newform) of type $(k, \varepsilon)$ on $\Gamma_0(N)$ is a nonzero
$f = \sum_{n \ge 1} a_n q^n$ in $S_k(N, \varepsilon)^{\mathrm{new}}$ that is an eigenvector of the Hecke operator $T_p$ for each
prime $p \nmid N$, given on $q$-expansions by Deligne and Serre's formula (1.6.1): for each prime $p \nmid N$ there is
$\lambda_p$ with

$$a_{pn} + \varepsilon(p)\, p^{k-1} a_{n/p} = \lambda_p\, a_n \qquad (n \ge 0,\ a_{n/p} = 0 \text{ if } p \nmid n);$$

and $f$ is normalized by $a_1 = 1$.

A different condition, a normalized eigenform for all the $T_p$ and $U_\ell$ whose system of eigenvalues does not occur at a
proper divisor of the level, defines the same forms by Atkin–Lehner–Li theory; this page states the definition by new forms
and the Petersson inner product.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.7, p. 509 ("On renvoie à [2] (dans le cas ε = 1) et à
  [6], [12], [13] (dans le cas général) pour la définition des formes paraboliques primitives (« newforms ») de type (k, ε)
  sur Γ₀(N). Si f = Σ aₙ qⁿ est une telle forme, on a a₁ = 1"); formula (1.6.1), p. 509, for $T_p$.
