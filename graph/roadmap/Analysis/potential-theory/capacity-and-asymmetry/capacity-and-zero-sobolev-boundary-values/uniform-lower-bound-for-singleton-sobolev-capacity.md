# Uniform lower bound for singleton Sobolev capacity

**Lemma (Kinnunen, §4.2, Lemma 4.14, pp. 100–101).** Let $n$ be a positive integer and let $n<p<\infty$. There is a constant $c=c(n,p)>0$ such that $\operatorname{cap}_p(\{x\})\ge c$ for every $x\in\mathbb R^n$. Here $\operatorname{cap}_p(\{x\})$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|Dw|^p)\,dy$ over $w\in W^{1,p}(\mathbb R^n)$ with $w\ge 1$ almost everywhere on an open neighborhood of $x$, and $Dw$ denotes the weak gradient.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Whole-space Morrey inequality](whole-space-morrey-inequality.md)

## Proof

Fix $x\in\mathbb R^n$ and an admissible $w$. Write $B(x,r)$ for the open Euclidean ball of radius $r$ centered at $x$. Choose $0<r\le 1$ such that $w\ge 1$ almost everywhere on $B(x,r)$. Take a smooth cutoff $\eta$ compactly supported in $B(x,2)$, equal to $1$ on $B(x,r)$, with $0\le\eta\le 1$ and $|D\eta|\le 2$.

The weak product rule gives $\eta w\in W^{1,p}(\mathbb R^n)$. Morrey's inequality gives a constant $C(n,p)>0$ such that for almost every pair $(y,z)\in\mathbb R^n\times\mathbb R^n$,

$$
|(\eta w)(y)-(\eta w)(z)|\le C(n,p)|y-z|^{1-n/p}\|D(\eta w)\|_{L^p(\mathbb R^n)}.
$$

Choose $y\in B(x,r)$ and $z\in B(x,4)\setminus B(x,2)$ for which the estimate holds, $(\eta w)(y)\ge 1$, and $(\eta w)(z)=0$. Both regions have positive measure, and the respective value conditions hold almost everywhere on them. Since $1\le |y-z|\le 5$, we obtain

$$
1\le C(n,p)5^{1-n/p}\|D(\eta w)\|_{L^p(\mathbb R^n)}.
$$

The product rule and cutoff bounds also give

$$
\|D(\eta w)\|_{L^p(\mathbb R^n)}^p\le 4^p\int_{\mathbb R^n}(|w|^p+|Dw|^p)\,dy.
$$

Combining the estimates bounds the energy of $w$ below by a positive constant depending only on $n$ and $p$, not on $x$ or $r$. Taking the infimum over admissible $w$ proves the claim.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.2, Lemma 4.14 and proof, pp. 100–101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
