# Euler product and functional equation of a weight-two newform

Let $f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i \tau}$, be a normalized newform of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../hecke-operators/hecke-operator.md) $T_p$
for $p \nmid N$, with $a_1 = 1$. Let $L(f, s) = \sum_{n \ge 1} a_n n^{-s}$, and let $\varepsilon \in \{-1, 1\}$ be the
[Fricke eigenvalue of $f$](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), $f \mid_2 W_N = \varepsilon f$, that is
$f(-1/(N\tau)) = \varepsilon N \tau^2 f(\tau)$; this page writes the sign with that convention. Then:

1. $L(f, s)$ has the Euler product (Oesterlé's (2.1.1))

    $$L(f, s) = \prod_{p \mid N} (1 - a_p p^{-s})^{-1} \prod_{p \nmid N} (1 - a_p p^{-s} + p^{1 - 2s})^{-1},$$

    an identity of Dirichlet series in the half-plane where they converge absolutely;
2. the $a_p$ are real numbers; $|a_p| \le 2\sqrt p$ for every prime $p$; $a_p = 0$ if $p^2 \mid N$, and $a_p \in \{1, -1\}$ if $p \mid N$ and $p^2 \nmid N$;
3. the entire function $\Lambda(f, s)$ of the
   [functional equation of the $L$-function of a newform](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md),
   which agrees with $N^{s/2} (2\pi)^{-s} \Gamma(s) L(f, s)$ where the Dirichlet series converges absolutely and satisfies
   $\Lambda(f, 2 - s) = -\varepsilon \Lambda(f, s)$, is of rapid decay at infinity in every vertical strip;
4. if $N$ is squarefree, then $\varepsilon = \prod_{p \mid N} (-a_p)$.

The relations of 1 are those of a [normalized eigenform](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md)
of weight $2$ on $\Gamma_0(N)$, which $f$ is by the [Atkin–Lehner theory](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md) of newforms; that
theory also gives the values of $a_p$ for $p \mid N$ in 2 and the formula of 4. The reality of $a_p$ for
$p \nmid N$ is the [self-adjointness argument](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), and the bound $|a_p| \le 2\sqrt p$ is the
[Ramanujan–Petersson bound in weight two](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md). For the decay in 3: the integral
$\Lambda(f, s) = \int_{N^{-1/2}}^\infty f(it) \bigl(N^{s/2} t^{s-1} - \varepsilon N^{1-s/2} t^{1-s}\bigr) \, dt$ of the proof of the functional equation bounds
$\Lambda(f, s)$ uniformly on each vertical strip; for $\operatorname{Re} s \ge 3$ the Dirichlet series $L(f, s)$ is bounded and Stirling's formula gives
$|\Gamma(s)| \ll |\operatorname{Im} s|^{\operatorname{Re} s - 1/2} e^{-\pi |\operatorname{Im} s|/2}$, so $\Lambda(f, s)$ decays exponentially there, and by the functional
equation also for $\operatorname{Re} s \le -1$; the Phragmén–Lindelöf principle on $-1 \le \operatorname{Re} s \le 3$ gives the same exponential decay, up to a power
of $|\operatorname{Im} s|$, in between.

## Depends on

- [Hecke operator](../hecke-operators/hecke-operator.md), for the eigenform condition
- [Fricke eigenvalue of a newform](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), for $\varepsilon$
- [Functional equation of the $L$-function of a newform](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), for $\Lambda(f, s)$

## Proof depends on

- [Is Normalized Eigenform iff hecke T](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the relations of 1 and the Euler product (2.1.1)
- [Atkin–Lehner theory of weight-two newforms](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md), for $f$ being an eigenform of the $U_p$, the values of $a_p$ for $p \mid N$, and 4
- [Hecke eigenvalues of a weight-two eigenform at primes not dividing the level are real](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), for the reality of $a_p$, $p \nmid N$
- [Ramanujan–Petersson bound for weight-two newforms](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md), for $|a_p| \le 2\sqrt p$, $p \nmid N$
- [Functional equation of the $L$-function of a newform](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), for the integral expression of $\Lambda(f, s)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
