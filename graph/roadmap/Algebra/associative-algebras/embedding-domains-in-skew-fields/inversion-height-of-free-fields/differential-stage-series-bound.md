# Laurent-series bound for differential inversion stages

Let $F$ be a division ring and $S\subseteq F$ a subring containing $1_F$ that generates $F$ as a division ring. Let $\delta:F\to F$ be additive with $\delta(ab)=\delta(a)b+a\delta(b)$ for all $a,b\in F$, and assume $\delta(S)\subseteq S$. For $T=S$ or $T=F$, the differential polynomial ring $T[x;\delta]$ has unique finite expansions in the powers $x^i$ for $i\ge 0$ with coefficients on the left, and multiplication satisfies $xa=ax+\delta(a)$ for $a\in T$. Put $R=S[x;\delta]$ and let $E=F(x;\delta)$ be the left division ring of fractions of $F[x;\delta]$, whose elements are left fractions $b^{-1}a$ with $a,b\in F[x;\delta]$ and $b\ne 0$. Use the natural inclusion $R\hookrightarrow E$.

To interpret the series, take the formal power series in $t$ with coefficients in $F$ on the right, with coefficientwise addition and multiplication determined by

$$
 a t=\sum_{i\ge 1}t^i\delta^{i-1}(a)\qquad(a\in F),
$$

where $\delta^0$ is the identity and higher powers denote iteration. Invert $t$ in this series ring to obtain the Laurent-series division ring, into which $E$ embeds by fixing $F$ and sending $x$ to $t^{-1}$. For every integer $n\ge 0$, each element of $E_n(R)$ has in that division ring a representation $(\sum_{i\ge 0}t^ia_i)t^{-r}$ with an integer $r\ge 0$ and all $a_i\in F_n(S)$.

## Depends on

- [Inversion stages inside a division ring](inversion-stages.md)
- [Subring containing the identity](../../../rings-and-fields/subring-with-identity.md)

## Proof depends on

- [A derivation preserving a subring preserves its inversion stages](derivation-preserves-inversion-stages.md)

## Sources

- Dolors Herbera and Javier Sánchez, The inversion height of the free field is infinite, Selecta Mathematica (N.S.) 21 (2015), 883–929, doi:10.1007/s00029-014-0168-4; arXiv:1303.5287v1, §2.1, pp. 4–5, and Proposition 3.4(i), p. 10, with the endomorphism equal to the identity.
