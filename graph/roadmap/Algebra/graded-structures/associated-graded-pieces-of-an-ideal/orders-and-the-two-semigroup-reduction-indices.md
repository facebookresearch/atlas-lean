# Factorization lengths and the two reduction indices

Let $G$ be a numerical semigroup with minimal generators $0<e=n_1<n_2<\cdots<n_d$, $d\ge1$. Let $K$ be a field, $R=K[[t^{n_1},\ldots,t^{n_d}]]$, $\mathfrak m=(t^{n_1},\ldots,t^{n_d})$ and $Q=(t^e)$. For $h\in G$, let $o(h)$ be the greatest number of generators summing to $h$, with repetition allowed and $o(0)=0$.

Define $U=\{h\in G:h-e\notin G\}$ using integer subtraction. Let $V$ consist of those $h\in G$ for which **no** expression of length $o(h)$ uses $e$. Then $0\in U\subseteq V$, both sets are finite, and

$$
\begin{aligned}
\min\{s\ge0:\mathfrak m^{s+1}\subseteq Q\}&=\max_{h\in U}o(h),\\
\min\{r\ge0:\mathfrak m^{r+1}=Q\mathfrak m^r\}&=\max_{h\in V}o(h).
\end{aligned}
$$

The minima are over integers and $\mathfrak m^0=R$. Every $h\in V$ satisfies $o(h)\le(d-1)(e-1)$.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Numerical semigroup](../../../NumberTheory/numerical-semigroups/basic/is-numerical-semigroup.md)
- [Numerical Semigroup Multiplicity](../../../NumberTheory/numerical-semigroups/basic/numerical-semigroup-multiplicity.md)
- [Reduction of an ideal](../../../RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md)
- [Apéry sites for an opening](../../../GameTheory/not-yet-classified/part-02/symmetric-semigroup-chomp/apery.md)

## Proof depends on

None.

## Expansion

Prove the support test for a finitely generated monomial ideal of power series. Distinguish a factorization using $e$ from a longest such factorization.

## Sources

Derived here. For the two indices in embedding dimension three see Yi-Huang Shen, *Tangent cone of numerical semigroup rings of embedding dimension three*, arXiv:0808.2162v2, pp. 1–2.
