# Orbifold Hurwitz numbers and the Johnson–Pandharipande–Tseng formula

The Johnson–Pandharipande–Tseng (JPT) formula generalizes the ELSV formula to $r$-orbifold Hurwitz numbers (ramification $(r, r, \dots, r)$ over $0$), expressing them as Abelian Hurwitz–Hodge integrals over the moduli stack $\overline{\mathcal{M}}_{g,n}(B\mathbb{Z}_r)$ of twisted curves.

Let $r \ge 1$ be an integer, $g \ge 0$, $n \ge 1$ with $2g - 2 + n > 0$, and let $\mu = (\mu_1, \dots, \mu_n) \in \mathbb{Z}_{>0}^n$ have sum $d = \sum_{i=1}^n \mu_i$ divisible by $r$. The **$r$-orbifold Hurwitz number** $H_g^{[r]}(\mu)$ is the connected double Hurwitz number with unlabeled profile $(r^{d/r})$ over $0$, labeled profile $\mu$ over $\infty$, and $b = 2g - 2 + \frac{d}{r} + n$ simple branch points.

**Theorem (Johnson–Pandharipande–Tseng 2011).** For every $r \ge 1$ and $2g - 2 + n > 0$, writing $\mu_i = r \lfloor \mu_i / r \rfloor + r \{\mu_i / r\}$ and $\bar\mu_i \equiv \mu_i \pmod r$,

$$H_g^{[r]}(\mu) = r^{1 - g + \sum_{i=1}^n \{\mu_i/r\}} \, b! \prod_{i=1}^n \frac{\mu_i^{\lfloor \mu_i/r \rfloor}}{\lfloor \mu_i/r \rfloor!} \int_{\overline{\mathcal{M}}_{g,n}(B\mathbb{Z}_r; -\bar\mu)} \frac{\sum_{k \ge 0} (-1)^k r^k \lambda_k^{(1)}}{\prod_{i=1}^n (1 - \mu_i \bar\psi_i)},$$

where $\lambda_k^{(1)}$ are the Chern classes of the weight-$1$ eigensheaf of the Hodge bundle on $\overline{\mathcal{M}}_{g,n}(B\mathbb{Z}_r)$ and $\bar\psi_i$ are the coarse cotangent-line classes (note $r^{1 - g + \sum \{\mu_i/r\}} \prod \mu_i^{\lfloor \mu_i/r\rfloor} = r^{1 - g + d/r} \prod (\mu_i/r)^{\lfloor \mu_i/r\rfloor}$). Setting $r = 1$ recovers the classical ELSV formula; direct $S_d$ monodromy checks confirm $H_0^{[2]}(2, 1, 1) = 24$, $H_0^{[2]}(4, 1, 1) = 384$, $H_0^{[2]}(2, 2, 2) = 192$, $H_0^{[3]}(3, 2, 1) = 54$, $H_0^{[2]}(1, 1, 1, 1) = 288$, and $H_1^{[2]}(2) = \frac{1}{2}$.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/lambda-classes-on-mbar-gn.md)
- [Moduli of finite-group covers with prescribed local monodromy](moduli-of-finite-group-covers-with-prescribed-local-monodromy.md)

## Proof depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/lambda-classes-on-mbar-gn.md)
- [The Ekedahl–Lando–Shapiro–Vainshtein (ELSV) formula](elsv-formula-and-its-proof/elsv-formula-for-simple-hurwitz-numbers.md)

## Expansion


This frontier node is still to be expanded into modular steps:

- moduli stack $\overline{\mathcal{M}}_{g,n}(BG)$ of twisted stable maps to the classifying stack $BG$ for a finite abelian group $G = \mathbb{Z}_r$ and Hurwitz–Hodge bundles $\mathbb{E}_\chi$ (Abramovich–Corti–Vistoli 2003);
- equivariant virtual localization on moduli of stable maps to the orbifold projective line $\mathbb{P}^1[r, 1]$ yielding the JPT formula (Johnson–Pandharipande–Tseng 2011, Theorem 1);
- topological recursion for $r$-orbifold Hurwitz numbers on the $r$-Lambert curve $x = -z^r + \ln z$, $y = z$ (Do–Leigh–Norbury 2016).

The [moduli of finite-group covers with prescribed local monodromy](moduli-of-finite-group-covers-with-prescribed-local-monodromy.md) describe the smooth-curve starting point. The remaining steps are the twisted stable-map compactification, the construction of the Hurwitz–Hodge bundles, the relative virtual localization calculation, and the specialization of [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md) to the $r$-Lambert curve.

## Sources

- P. Johnson, R. Pandharipande, and H.-H. Tseng, *Abelian Hurwitz–Hodge integrals*, Michigan Math. J. 60 (2011), Theorem 1, pp. 171–198, [https://doi.org/10.1307/mmj/1301586310](https://doi.org/10.1307/mmj/1301586310).
- N. Do, O. Leigh, and P. Norbury, *Orbifold Hurwitz numbers and Eynard–Orantin invariants*, Math. Res. Lett. 23 (2016), Theorem 1, pp. 1281–1327, [https://doi.org/10.4310/MRL.2016.v23.n5.a3](https://doi.org/10.4310/MRL.2016.v23.n5.a3).
