# The distinguished Morava p-series quotient

Let $R=E_0$ and $F$ be the universal deformation formal group in a
coordinate $x$. Its residue formal group has finite height $n$ over a
perfect field of characteristic $p$. The $R$-module
$R[[x]]/([p]_F(x))$ is free with basis $1,x,\ldots,x^{p^n-1}$.
Multiplication by $[p]_F(x)$ on $R[[x]]$ is injective.

## Proof sketch

Modulo the maximal ideal the series has order $p^n$ with invertible
leading coefficient. Formal Weierstrass division in the complete
local ring gives a remainder polynomial of degree less than $p^n$.
Uniqueness makes this polynomial a unique representative of its residue
class modulo the series. Applying uniqueness to the zero dividend with
zero remainder also proves injectivity of multiplication.

## Depends on

- [Lubin–Tate deformation representability](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [Formal group law of a complex orientation](../../../../complex-oriented-cohomology/orientation-formal-group-law.md)

## Sources

- Mathlib Community, [*Weierstrass preparation for formal power series*](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L491-L594), pinned edition, `PowerSeries.exists_isWeierstrassDivision` and `PowerSeries.IsWeierstrassDivision.elim`.
- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Lemma 3.11, pp. 337–338 (arXiv v2 Lemma 3.19).
- N. P. Strickland, *Finite subgroups of formal groups*, Journal of Pure and Applied Algebra 121 (1997), 161–208; [expanded author edition](https://strickland1.org/research/subgp.pdf), Proposition 3.3, p. 5, for the distinguished power-series kernel basis.
