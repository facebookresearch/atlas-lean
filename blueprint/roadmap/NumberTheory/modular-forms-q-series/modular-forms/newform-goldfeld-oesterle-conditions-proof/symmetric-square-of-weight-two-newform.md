# Symmetric square of a weight-two newform

Let $f = \sum_{n \ge 1} a_n q^n$ be a normalized newform of weight $2$ and level $N$, let $\lambda$ be the completely
multiplicative function with $\lambda(p) = -1$ for every prime $p$, and let

$$L(\mathrm{Sym}^2 f, w) = \prod_{p \nmid N} (1 - p^{1 - w})^{-1}\, L(f, \tfrac w2)\, L(f \otimes \lambda, \tfrac w2),$$

as in Oesterlé's §2.3, a Dirichlet series converging absolutely for $\operatorname{Re} w > 3$. Then:

1. $L(\mathrm{Sym}^2 f, w)$ extends to a holomorphic function on an open set containing the half-plane $\operatorname{Re} w \ge 2$;
2. for every $\sigma_1 \ge 2$ there are constants $C \ge 0$ and $0 \le c < \pi/2$ such that this extension is bounded by
   $C e^{c |\operatorname{Im} w|}$ on $2 \le \operatorname{Re} w \le \sigma_1$, $|\operatorname{Im} w| \ge 2$;
3. its value at $w = 2$ is not $0$.

A normalized newform of weight $2$ and level $N$ is a normalized eigenform of weight $2$ on $\Gamma_0(N)$ with $a_p$ real at the primes
$p \mid N$, by the [Atkin–Lehner theory](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md) of newforms,
so 1–3 are those of the [symmetric square of a weight-two Hecke eigenform with real coefficients at the primes dividing the
level](symmetric-square-of-weight-two-hecke-eigenform.md), which derives them from the Rankin–Selberg series of $f$ and the
behaviour of $1/\zeta$ on $\operatorname{Re} \ge 1$.

Oesterlé states more ((2.3.1)–(2.3.4), after Shimura and Gelbart–Jacquet): the completion of $L(\mathrm{Sym}^2 f, w)$ by its
archimedean factor is entire and satisfies $\Lambda(\mathrm{Sym}^2 f, 3 - w) = \Lambda(\mathrm{Sym}^2 f, w)$ for squarefree $N$, and the
value at $2$ is a positive multiple of the Petersson norm of $f$ (Ogg). Only 1–3 are used for Goldfeld's condition (C4).

## Depends on

- [Hecke operator](../hecke-operators/hecke-operator.md), for the eigenform condition

## Proof depends on

- [Symmetric square of a weight-two Hecke eigenform with real coefficients at the primes dividing the level](symmetric-square-of-weight-two-hecke-eigenform.md), for 1–3
- [Atkin–Lehner theory of weight-two newforms](weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms.md), for $f$ being a normalized eigenform on $\Gamma_0(N)$ with $a_p$ real at the primes $p \mid N$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.3, (2.3.1)–(2.3.4), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
