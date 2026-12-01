# Euler product and functional equation of a weight-two newform

Let $f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i \tau}$, be a normalized newform of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../hecke-operators/hecke-operator.md) $T_p$
for $p \nmid N$, with $a_1 = 1$. Let $L(f, s) = \sum_{n \ge 1} a_n n^{-s}$. Then:

1. $L(f, s)$ has the Euler product (Oesterlé's (2.1.1))

    $$L(f, s) = \prod_{p \mid N} (1 - a_p p^{-s})^{-1} \prod_{p \nmid N} (1 - a_p p^{-s} + p^{1 - 2s})^{-1},$$

    an identity of Dirichlet series in the half-plane where they converge absolutely;
2. the $a_p$ are real numbers; $|a_p| \le 2\sqrt p$ for every prime $p$; $a_p = 0$ if $p^2 \mid N$, and $a_p \in \{1, -1\}$ if $p \mid N$ and $p^2 \nmid N$;
3. there is $\varepsilon \in \{-1, 1\}$ with $f(-1/(N\tau)) = -\varepsilon N \tau^2 f(\tau)$, and the function
   $s \mapsto N^{s/2} (2\pi)^{-s} \Gamma(s) L(f, s)$ extends to an entire function $\Lambda(f, s)$ on $\mathbb{C}$, of rapid
   decay at infinity in every vertical strip, with $\Lambda(f, 2 - s) = \varepsilon \Lambda(f, s)$;
4. if $N$ is squarefree, then $\varepsilon = -\prod_{p \mid N} (-a_p)$.

Oesterlé's §2.1 prints the functional equation as $\Lambda(f, 1 - s) = \varepsilon \Lambda(f, s)$; with this normalization of
$\Lambda$ the symmetry is $s \mapsto 2 - s$, as in B. Gross and D. Zagier, *Heegner points and derivatives of
L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, (7.1) (p. 231).

The relations of 1 are those of a [normalized eigenform](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md)
of weight $2$ on $\Gamma_0(N)$, which $f$ is by the [Atkin–Lehner theory](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md) of newforms; that
theory also gives the values of $a_p$ for $p \mid N$ in 2, the sign $\varepsilon$ of 3 and the formula of 4. The reality of $a_p$ for
$p \nmid N$ is the [self-adjointness argument](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), and the bound $|a_p| \le 2\sqrt p$ is the
[Ramanujan–Petersson bound in weight two](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md). The continuation, decay and functional equation
of 3 are the functional equation of the $L$-function of a weight-two Fricke eigenform on $\Gamma_0(N)$ (page
af_b748ef558f820b6272bd0c4a, `zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md`,
in the open pull request #11357; this page should link it once that page is on `main`; its sign there is the Fricke
eigenvalue $-\varepsilon$), applied with the sign of the Atkin–Lehner theory.

## Depends on

- [Hecke operator](../hecke-operators/hecke-operator.md), for the eigenform condition

## Proof depends on

- [Is Normalized Eigenform iff hecke T](../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the relations of 1 and the Euler product (2.1.1)
- [Atkin–Lehner theory of weight-two newforms](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md), for $f$ being an eigenform of the $U_p$ and of the Fricke involution, the values of $a_p$ for $p \mid N$, and 4
- [Hecke eigenvalues of a weight-two eigenform at primes not dividing the level are real](weight-two-newform-euler-product-and-sign-proof/reality-of-newform-hecke-eigenvalues.md), for the reality of $a_p$, $p \nmid N$
- [Ramanujan–Petersson bound for weight-two newforms](weight-two-newform-euler-product-and-sign-proof/ramanujan-petersson-bound-weight-two.md), for $|a_p| \le 2\sqrt p$, $p \nmid N$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
