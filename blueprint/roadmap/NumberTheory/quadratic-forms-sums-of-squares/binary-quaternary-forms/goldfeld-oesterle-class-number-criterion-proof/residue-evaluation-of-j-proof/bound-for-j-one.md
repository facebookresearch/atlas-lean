# The bound for $J_1(U)$

Let $-d$ be the discriminant of an imaginary quadratic field, with $d > 4$
([fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)), and let $M$, $\gamma(s) = M^s \Gamma(s)^2$, $\Psi$ and, for real $U$, $G(U, s)$ be as in
[Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md). Let $0 < \eta \le 1/4$ and $\eta' > 0$, and let $\Delta$ be the path,
oriented upwards, made of the half-lines $\{1 + it : t \le -\eta'\}$ and $\{1 + it : t \ge \eta'\}$ and the segments
$[1 - i\eta', 1 - \eta - i\eta']$, $[1 - \eta - i\eta', 1 - \eta + i\eta']$ and $[1 - \eta + i\eta', 1 + i\eta']$, and suppose
that $\Psi$ extends holomorphically to a neighbourhood of $\Delta$, still written $\Psi$. Put
$J_1(U) = \int_\Delta d^{s - 1} \gamma(s) \Psi(s) G(U, s) (s - 1)^{-3} \, \frac{ds}{2\pi i}$ and
$c_3 = \int_\Delta |\gamma(s) \Psi(s) (s - 1)^{-3}| \, \frac{|ds|}{2\pi}$.

**Lemma.** The integral defining $c_3$ is finite, and for every real $U \ge 1$ (Oesterlé's (3.2.2))

$$|J_1(U)| \le c_3 \sup_{s \in \Delta} |G(U, s)|.$$

## Proof

On the half-lines of $\Delta$, $\gamma \Psi$ is of rapid decay and $|(s - 1)^{-3}| \le \eta'^{-3}$; on the three segments the
integrand is continuous. So $c_3 < \infty$. On $\Delta$, $\operatorname{Re} s \le 1$ and $d > 4$, so
$|d^{s - 1}| = d^{\operatorname{Re} s - 1} \le 1$, and the bound follows by estimating the integrand of $J_1(U)$.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), for $d$
- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $\gamma$, $\Psi$ and $G(U, s)$

## Proof depends on

- [Oesterlé's partial Euler products on $\operatorname{Re} s > 1/2$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/partial-euler-holomorphic.md), for the continuity of $G(U, \cdot)$ on $\Delta$, where $\operatorname{Re} s \ge 1 - \eta \ge 3/4$
- [Modulus of a complex power of a positive real](../../../../zeta-l-functions/dirichlet-l-functions/perron-s-formula/norm-cpow-of-real.md), for $|d^{s - 1}| \le 1$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3, the setting ($-d$ the discriminant of an imaginary quadratic field, $d > 4$) (p. 314), and §3.2 (p. 315),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): (3.2.2) and $c_3$.
