# Super McDuffness implies uniform super McDuffness

**Theorem (Cao, Yao and Zhou, Theorem 1.1).** Let $M$ be a type II$_1$ factor. Then $M$ is super McDuff if and only if it is uniformly super McDuff, with the following conventions for super McDuffness.

- **Separable predual:** Fix an arbitrary free ultrafilter $\omega$ on $\mathbb N$. The factor $M$ is super McDuff when the relative commutant $M'\cap M^\omega$ of the diagonal copy of $M$ in its tracial ultrapower $M^\omega$ is a type II$_1$ factor (Definition 2.1(ii)). This condition is independent of $\omega$: Proposition 2.2 and Remark 2.4 identify it with finitary McDuffness together with the qualitative conjugacy condition below, neither of which involves an ultrafilter.
- **Nonseparable predual:** Use finitary McDuffness together with the following qualitative conjugacy condition (Definition 2.3(ii)). Let $M_1$ be the operator-norm unit ball of $M$, let $\tau$ be its normalized trace, and write $\|a\|_2=\tau(a^*a)^{1/2}$ and $[a,b]=ab-ba$. For every finite $F\subseteq M_1$ and every $\varepsilon>0$, there exist a finite $G\subseteq M_1$ and $\delta>0$ such that any projections $p,q\in M$ with $\tau(p)=\tau(q)$, $\|[p,y]\|_2<\delta$ and $\|[q,y]\|_2<\delta$ for all $y\in G$ admit a unitary $w\in M$ with $\|wpw^*-q\|_2<\varepsilon$ and $\|[w,x]\|_2<\varepsilon$ for every $x\in F$. This convention does not require an ultrapower characterization (Remark 2.4).

The [three-unitary criterion for approximate projection conjugacy](three-unitary-projection-conjugacy.md) is the finite step used in both cases. It separates qualitative conjugacy from the perturbation property needed to bound the size of the test set and the input tolerance.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Gamma, McDuff and super McDuff properties](../central-sequence-properties.md)
- [Uniform super McDuffness](uniform-super-mcduffness.md)

## Proof depends on

- [Three-unitary criterion for approximate projection conjugacy](three-unitary-projection-conjugacy.md)

## Sources

- X. Cao, Z. Yao and X. Zhou, [Super McDuff and uniformly super McDuff II$_1$ factor](https://arxiv.org/abs/2611.04842v1), Section 1, Theorem 1.1, p. 2; Section 2, Definition 2.1(ii), p. 3, Proposition 2.2 and Definition 2.3(ii), p. 4, and Remark 2.4, pp. 4–5; Proposition 2.10 and its introductory sentence, pp. 12–13.
