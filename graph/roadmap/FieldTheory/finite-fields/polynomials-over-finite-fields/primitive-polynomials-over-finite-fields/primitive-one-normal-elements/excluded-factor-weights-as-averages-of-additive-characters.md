# Excluded-factor weights as averages of additive characters

In the setting of [Frobenius coordinates of the trace hyperplane](frobenius-coordinates-of-the-trace-hyperplane.md), let $T$ be a set of distinct monic irreducible factors of $D$ and, for $x\in V$,

$$
w_T(x)=\prod_{P\in T}\frac{\mathbf 1_{(D/P)(\sigma)x\ne0}}{1-q^{-\deg P}}.
$$

For $S\subseteq T$ let $H_S$ be the set of families $\eta=(\eta_P)_{P\in S}$ of nontrivial additive characters $\eta_P:k_P\to\mathbb C^\times$, and $\psi_\eta(x)=\prod_{P\in S}\eta_P(\pi_P(x))$. Then $|H_S|=\prod_{P\in S}(q^{\deg P}-1)$, each $\psi_\eta$ is an additive character of $V$, nontrivial when $S\ne\varnothing$, and

$$
w_T(x)=\sum_{S\subseteq T}\frac{(-1)^{|S|}}{|H_S|}\sum_{\eta\in H_S}\psi_\eta(x)\qquad(x\in V).
$$

## Depends on

- [Frobenius coordinates of the trace hyperplane](frobenius-coordinates-of-the-trace-hyperplane.md): the residue maps $\pi_P:V\to k_P$ and $(D/P)(\sigma)x=0\iff\pi_P(x)=0$.
- [Pairing additive and multiplicative characters in a sum](../../../../../NumberTheory/exponential-sums/gauss-sums-of-characters/pairing-additive-and-multiplicative-characters-i.md): additive characters.

## Proof depends on

- For a finite abelian group $k$ and $y\in k$, $\sum_\eta\eta(y)=|k|\,\mathbf 1_{y=0}$ over the complex additive characters $\eta$ of $k$ (Mathlib, `AddChar.sum_apply_eq_ite`).
- A finite abelian group $k$ has exactly $|k|$ complex additive characters (Mathlib, `AddChar.card_eq`).
- [Counting finite dependent tuples](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-dependent-tuples.md): the cardinality of a finite product is the product of the cardinalities, for $|H_S|$.
- Expansion of a product of sums over the subsets (Mathlib, `Finset.prod_add`).
- [Frobenius coordinates of the trace hyperplane](frobenius-coordinates-of-the-trace-hyperplane.md): joint surjectivity of the residue maps.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
