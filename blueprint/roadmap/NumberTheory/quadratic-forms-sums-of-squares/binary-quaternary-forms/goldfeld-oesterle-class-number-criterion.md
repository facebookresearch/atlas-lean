# Oesterlé's form of Goldfeld's class number criterion

For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and $B(s) = \sum_{n \ge 1} b_n n^{-s}$, write
$A \ll B$ if $|a_n| \le b_n$ for every $n \ge 1$. Let $F$ be a function on a vertical strip or
half-plane. The page reads Oesterlé's « à décroissance rapide à l'infini dans toute bande verticale »
as: for every $k \ge 0$ and every bounded interval $I$ such that the lines $\operatorname{Re} s = \sigma$,
$\sigma \in I$, lie in that strip or half-plane, $|F(\sigma + it)| \, |t|^k$ stays bounded as
$|t| \to \infty$, uniformly for $\sigma \in I$; $F$ is then of rapid decay at infinity in vertical strips.

Let $M > 0$ be a real number and let $\Psi(s) = \sum_{n \ge 1} \psi_n n^{-s}$ be a Dirichlet series;
put $\gamma(s) = M^s \Gamma(s)^2$. Then there is a constant $c > 0$, depending only on $M$ and $\Psi$,
with the following property.

Let $D = -d$ be a fundamental discriminant with $d > 4$, let $K = \mathbb{Q}(\sqrt{D})$, let
$\chi = \left(\frac{D}{\cdot}\right)$ be the Kronecker symbol, let $\zeta_K(s) = \zeta(s) L(s, \chi)$ be the
Dedekind zeta function of $K$, let $h(D)$ be the Gauss class number of $D$, and let $P(d)$ be the set
of primes dividing $d$ other than the largest one. Let $G$ be a Dirichlet series such that:

- **(C1)** $\Psi(s) \ll \zeta(2s - 1)^2$ and $G(s) \ll \left(\zeta_K(s - \tfrac12) / \zeta(2s - 1)\right)^2$; in particular
  $\Psi$ converges absolutely for $\operatorname{Re} s > 1$ and $G$ for $\operatorname{Re} s > \tfrac32$;
- **(C2)** $G$ is an Euler product $\prod_p G_p$ in which, for each prime $p$,
  $G_p(s) = \dfrac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}{(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}$ with complex
  numbers $\alpha_p, \beta_p, \alpha'_p, \beta'_p$ of absolute value at most $\sqrt p$;
- **(C3)** the function $d^s \gamma(s) \Psi(s) G(s)$ extends to an entire function on $\mathbb{C}$, of rapid decay
  at infinity in vertical strips, invariant under $s \mapsto 2 - s$, with a zero of order at least
  $3$ at $s = 1$;
- **(C4)** $\Psi$ extends holomorphically to a neighbourhood of the half-plane $\operatorname{Re} s \ge 1$, has a
  simple zero at $s = 1$, and $\gamma \Psi$ is of rapid decay at infinity in the vertical strips of that
  half-plane.

Then

$$c \, h(D) \ge \min\Bigl(1, \prod_{p \in P(d)} \frac{|G_p(1)|}{1 + p^{-1}}\Bigr) \log d .$$

## Remarks

**The source's claims beyond the statement above.** Oesterlé states Théorème 2 for an imaginary quadratic field $K$ of discriminant $-d$, $d > 4$, and its class number $h = h(-d)$; the statement above uses the fundamental discriminant $D = -d$ and the Gauss class number $h(D)$. Oesterlé (§3.6) writes: « Comme la constante $c_6$ intervenant dans le théorème 2 ne dépend que de $M$ et $\Psi$ … le théorème 2 permet, pour tout $h \ge 1$, de majorer de façon effective les $d$ … tels que $h(-d) = h$. » Oesterlé (§3.5) writes: « où $c_7(\lambda)$ dépend de $\lambda$, $\Psi$ et $M$, mais pas de $G$, $K$, $h$ et $d$, est effectivement calculable, et tend vers zéro lorsque $\lambda$ tend vers $+\infty$. » His introduction says: « Au numéro 3, on trouvera une démonstration très simplifiée du théorème de Goldfeld. » Goldfeld (1976, Theorem 1, p. 624) writes: "Let E be an elliptic curve over Q with conductor N. If E has complex multiplication and the L-function associated to E has a zero of order g at s = 1, then for any real primitive Dirichlet character … with (d, N) = 1 and d > …, we have … where … is suitably chosen so that …, and the constants c1, c2 > 0 can be effectively computed and are independent of g, N and d."

## Expansion

This node is still to be broken down. A good expansion states and links:

- the steps of Oesterlé's proof in §§3.1–3.5: the fundamental identity (3.1.1), from (C3) and the
  residue theorem, and its splitting $J(U) = -J(U^*)$ along the primes below and above a parameter $U$
  (3.1.2)–(3.1.4), which are
  [Oesterlé's (3.1.1)](../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-integral-l-series-eq-zero.md)
  and [Oesterlé's fundamental identity $J(U) = -J(U^*)$](../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md);
  the contour shift of §3.2, giving
  $J(U) = c_1 G(U, 1)\bigl(\log d + G'(U, 1)/G(U, 1) + c_2\bigr) + J_1(U)$ with
  $|J_1(U)| \le c_3 \sup_{s \in \Delta} |G(U, s)|$, from (C4); Lemmas 1–3 of §3.3 on positivity, monotonicity
  and convexity of the integrals $\int x^{-s}(s - a)^{-m} \, ds / 2\pi i$, whose values are the
  [inverse Mellin transform of $(s - a)^{-m}$](../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow.md),
  and their comparison for measures with comparable distribution functions; the bound $|J(U^*)| \le J_1 + J_2 + J_3$ and Proposition 1 of
  §3.4; and the choice of $U$ with Lemme 1 and the inequalities (3.5.1)–(3.5.6) of §3.5;
- the arithmetic inputs from §1: the partial zeta functions of the ideal classes (§1.2), whose classes
  are the [form classes of discriminant $D$](form-classes-and-proper-ideal-classes/form-classes-equiv-proper-ideal-classes.md);
  the reduced forms with their
  [coefficient bounds](bounds-for-reduced-binary-quadratic-forms/coefficient-bounds.md)
  $a \le \sqrt{d/3}$, $c \ge \sqrt d/2$, and the expressions (1.3.1)–(1.3.2) of $\zeta_K(s)$ and
  $\zeta_K(s)/\zeta(2s)$ through them (§1.3); the bound
  [$p^{h(D)} \ge |D|/4$ for a split prime $p$](../../algebraic-number-theory/quadratic-fields/split-prime-power-class-number-bound.md)
  (§1.4 a)); the bound $\sum_{n \le \sqrt d/2} \nu_n \le h(D)$ for the coefficients $\nu_n$ of
  $\zeta_K(s)/\zeta(2s)$ (§1.4 b)); the
  [factorization $\zeta_K(s) = \zeta(s) L(s, \chi)$](../../zeta-l-functions/dirichlet-l-functions/dedekind-zeta-quadratic-field-factorization.md)
  (§1.1); and, in the proof of Lemme 1 of §3.5,
  [$2^{\omega(D) - 1} \mid h(D)$ from genus theory](genus-two-power-dvd-class-number.md);
- the estimates the exposé only sketches and refers to Oesterlé's announced article *Résolution effective
  du problème du nombre de classes des corps quadratiques imaginaires*: the integral bound for $N_q(t)$
  in §1.3, the residue bounds (3.4.7)–(3.4.9), and the computation of the polynomial $P$ in the proof of
  Proposition 1 a), each with a source or a recorded computation.

## Depends on

- [Gauss class number of a discriminant](kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Kronecker symbol](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md)
- [Prime number](../../primes-primality/prime-number.md), for $P(d)$ and the Euler factors $G_p$
- [Dedekind zeta function of a quadratic field as $\zeta(s) L(s, \chi_D)$](../../zeta-l-functions/dirichlet-l-functions/dedekind-zeta-quadratic-field-factorization.md), for $\zeta_K$
- [Euler Factor](../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md), for the factors $G_p$ of (C2)
- [Rapid Decay In Strips](../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/rapid-decay-in-strips.md), for the decay conditions of (C3) and (C4)

## Proof depends on

- [A split prime to the power of the class number is at least $|D|/4$](../../algebraic-number-theory/quadratic-fields/split-prime-power-class-number-bound.md), for §1.4 a) in Lemme 1 of §3.5
- [Genus theory bound on the prime divisors of a fundamental discriminant](genus-two-power-dvd-class-number.md), for $2^{\omega(D) - 1} \mid h(D)$ in Lemme 1 of §3.5

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3: conditions (C1)–(C4) (p. 314), Théorème 2 (p. 318), its proof in §§3.1–3.5 (pp. 314–319) and §3.6 (p. 319); §§1.1–1.4 (pp. 311–312) for the arithmetic inputs, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). Displays typed from the Numdam page images: (C1), p. 314, « On a $\Psi(s) \ll \zeta(2s-1)^2$ et $G(s) \ll \left(\frac{\zeta_K(s - (1/2))}{\zeta(2s - 1)}\right)^2$ ; en particulier $\Psi$ (resp. $G$) est absolument convergente pour $\mathrm{Re}(s) > 1$ (resp. pour $\mathrm{Re}(s) > \frac32$). »; Théorème 2, p. 318, « Il existe une constante $c_6 > 0$ dépendant de $M$ et $\Psi$ (mais pas de $G$, $K$, $h$ et $d$) telle que l'on ait $c_6 h \ge \inf\Bigl(1, \prod_{p \in P(d)} \Bigl|\frac{G_p(1)}{1 + p^{-1}}\Bigr|\Bigr) \log d$. »
- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Theorem 1 (p. 624), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/), for Goldfeld's original theorem.
- Dorian M. Goldfeld, *The conjectures of Birch and Swinnerton-Dyer and the class numbers of quadratic fields*, Journées Arithmétiques de Caen, Astérisque 41–42 (1977), 219–227, Theorem 1 (p. 221), [https://www.numdam.org/item/AST_1977__41-42__219_0/](https://www.numdam.org/item/AST_1977__41-42__219_0/).
