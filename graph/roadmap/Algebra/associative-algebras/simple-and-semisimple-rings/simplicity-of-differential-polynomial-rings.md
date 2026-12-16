# Simplicity of differential polynomial rings

Let $R$ be an associative ring with identity and let $\delta:R\to R$ be additive, with $\delta(ab)=\delta(a)b+a\delta(b)$ for $a,b\in R$. Form the differential polynomial ring $S=R[x;\mathrm{id}_R,\delta]$. As a left $R$-module it is free on $1,x,x^2,\ldots$: each element has a unique expression $\sum_{i\ge0} a_i x^i$ with only finitely many nonzero $a_i\in R$. Multiplication extends that of $R$ and satisfies

$$
xr=rx+\delta(r)\qquad(r\in R).
$$

Then $S$ is simple if and only if both of the following conditions hold:

1. Whenever a two-sided ideal $J\subseteq R$ satisfies $\delta(J)\subseteq J$, either $J=0$ or $J=R$.
2. The center $Z(S)=\{c\in S:cs=sc\text{ for every }s\in S\}$ is a field.

The first condition is called $\delta$-simplicity of $R$. The second concerns the center of the extension, not just the elements of $R$ killed by $\delta$.

## Depends on

- [Ring with identity](../../rings-and-fields/ring-with-identity.md) gives the coefficient ring convention; multiplication in $R$ is not assumed commutative.
- [Simplicity of a ring and its two-sided ideals](simple-ring.md) uses two-sided ideals of $S$ for simplicity, whereas Definition 4.5 (v2, p. 8) tests the invariant two-sided ideals in $R$.
- [Field](../../rings-and-fields/field.md) specifies the condition on $Z(S)$: it is nonzero and its nonzero elements are invertible in the center.

## Proof depends on

- Proposition 4.6 (v2, p. 9) shows necessity of $\delta$-simplicity: a nonzero proper $\delta$-invariant two-sided ideal $J$ of $R$ would give a nonzero proper two-sided ideal $JS$ of $S$.
- Remark 4.8 (v2, p. 9) supplies the other necessary condition: simplicity of $S$ makes every nonzero element of $Z(S)$ invertible in $Z(S)$.
- Lemma 4.13 (v2, pp. 10–11) uses $\delta$-simplicity to find, for each nonzero $b\in S$, a monic element of the same degree in the two-sided ideal $SbS$.
- Proposition 4.14 (v2, p. 11) uses a monic element of least degree in a nonzero two-sided ideal to obtain a nonzero member of $Z(S)$ in that ideal, which is a unit when $Z(S)$ is a field.

## Expansion

Formalize Theorem 4.15 for the differential polynomial ring with left coefficients, distinguishing invariant ideals in the coefficient ring from two-sided ideals in the extension.

## Sources

- Johan Öinert, Johan Richter and Sergei D. Silvestrov, [*Maximal commutative subrings and simplicity of Ore extensions*](https://doi.org/10.1142/S0219498812501927), *Journal of Algebra and Its Applications* **12** (2013), no. 4, article 1250192. Locators for [arXiv:1111.1292v2](https://arxiv.org/abs/1111.1292v2): unital associative rings, Definition 2.1 and (1), p. 3; Definition 4.5, p. 8; Proposition 4.6 and Remark 4.8, p. 9; Lemma 4.13, Proposition 4.14 and Theorem 4.15 with proof, pp. 10–11.
- Mathlib, [`Subring.mem_center_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Subring/Basic.lean#L373-L374), for the commutation test defining $Z(S)$.
