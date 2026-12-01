# Atkin–Lehner theory of weight-two newforms

Let $f = \sum_{n \ge 1} a_n q^n$ be a normalized newform of weight $2$ and level $N$: a newform of
weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the [Hecke operators](../../hecke-operators/hecke-operator.md) $T_p$ for $p \nmid N$, with $a_1 = 1$. Then:

1. $f$ is an eigenform of the operators $U_p$ for the primes $p \mid N$, so that $f$ is a
   [normalized eigenform](../../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md) of weight $2$ on $\Gamma_0(N)$;
2. $f$ is an eigenform of the Fricke involution: there is $\varepsilon \in \{-1, 1\}$ with $f(-1/(N\tau)) = -\varepsilon N \tau^2 f(\tau)$;
3. $a_p = 0$ if $p^2 \mid N$, and $a_p \in \{1, -1\}$ if $p \mid N$ and $p^2 \nmid N$;
4. if $N$ is squarefree, then $\varepsilon = -\prod_{p \mid N} (-a_p)$.

The [steps of the proof](atkin-lehner-theory-of-weight-two-newforms-proof/README.md) go through the old and new subspaces
on $\Gamma_0(N)$, Atkin and Lehner's main lemma and multiplicity one for newforms, and the stability of the new subspace
under $U_p$ and the Fricke involution. Claims 1 and 2 are
[Newforms are $U_p$- and Fricke eigenforms](atkin-lehner-theory-of-weight-two-newforms-proof/newforms-are-u-p-and-fricke-eigenforms.md),
claim 3 is
[Hecke eigenvalues of a newform at primes dividing the level](atkin-lehner-theory-of-weight-two-newforms-proof/hecke-eigenvalues-of-a-newform-at-primes-dividing-the-level.md),
and claim 4 is
[The Fricke sign of a newform of squarefree level](atkin-lehner-theory-of-weight-two-newforms-proof/fricke-sign-of-a-newform-of-squarefree-level.md).

## Depends on

- [Hecke operator](../../hecke-operators/hecke-operator.md), for the eigenform condition

## Proof depends on

- [Newforms are $U_p$- and Fricke eigenforms](atkin-lehner-theory-of-weight-two-newforms-proof/newforms-are-u-p-and-fricke-eigenforms.md), for claims 1 and 2
- [Hecke eigenvalues of a newform at primes dividing the level](atkin-lehner-theory-of-weight-two-newforms-proof/hecke-eigenvalues-of-a-newform-at-primes-dividing-the-level.md), for claim 3
- [The Fricke sign of a newform of squarefree level](atkin-lehner-theory-of-weight-two-newforms-proof/fricke-sign-of-a-newform-of-squarefree-level.md), for claim 4

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
