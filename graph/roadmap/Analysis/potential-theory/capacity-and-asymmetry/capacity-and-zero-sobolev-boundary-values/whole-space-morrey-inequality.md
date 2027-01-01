# Whole-space Morrey inequality

**Theorem (Kinnunen, §3.3, Theorem 3.23, p. 75).** Let $n$ be a positive integer and $n<p<\infty$. There is a constant $C(n,p)>0$ such that for every $f\in W^{1,p}(\mathbb R^n)$,

$$
|f(y)-f(z)|\le C(n,p)|y-z|^{1-n/p}\|Df\|_{L^p(\mathbb R^n)}
$$

for Lebesgue-almost every pair $(y,z)\in\mathbb R^n\times\mathbb R^n$. Here $Df$ is the weak gradient and $|y-z|$ is the Euclidean distance.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof

First let $f\in W^{1,p}(\mathbb R^n)$ be smooth. For a closed coordinate cube $Q$ of side length $\ell>0$, let $f_Q=\ell^{-n}\int_Q f(y)\,dy$. Fix $z\in Q$. Integrating $Df$ along the segment from $z$ to $y$ and averaging over $y\in Q$ gives, after the change of variables $\xi=z+t(y-z)$ for $0<t\le 1$,

$$
|f(z)-f_Q|\le n\ell^{1-n}\int_0^1 t^{-n}\int_{z+t(Q-z)}|Df(\xi)|\,d\xi\,dt.
$$

The scaled cube $z+t(Q-z)$ lies in $Q$ and has volume $(t\ell)^n$. Hölder's inequality bounds the right-hand side by

$$
n\ell^{1-n/p}\|Df\|_{L^p(Q)}\int_0^1 t^{-n/p}\,dt.
$$

The integral is finite because $p>n$. For distinct $y,z\in\mathbb R^n$, take $Q$ centered at their midpoint with side length $|y-z|$. Apply the bound at both points and use the triangle inequality through $f_Q$ and $\|Df\|_{L^p(Q)}\le\|Df\|_{L^p(\mathbb R^n)}$. The case $y=z$ is immediate.

For general $f\in W^{1,p}(\mathbb R^n)$, fix a nonnegative smooth mollifier $\varphi$ of integral one with $\varphi(x)=0$ for $|x|\ge 1$. For $\varepsilon>0$, put $\varphi_\varepsilon(x)=\varepsilon^{-n}\varphi(x/\varepsilon)$ and $f_\varepsilon=f*\varphi_\varepsilon$, where $*$ denotes convolution. The gradient satisfies $Df_\varepsilon=(Df)*\varphi_\varepsilon$, so Young's convolution inequality gives $\|Df_\varepsilon\|_{L^p(\mathbb R^n)}\le\|Df\|_{L^p(\mathbb R^n)}$. By Lemma 1.18(2), this standard mollification converges to $f$ almost everywhere as $\varepsilon\to 0$. Apply the smooth estimate to $f_\varepsilon$ and pass to the limit at pairs for which both pointwise limits hold. These pairs have full product measure.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.3, Theorem 3.23 and proof, pp. 75–77](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=78); [§1.6, standard mollifier, pp. 13–14](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=16), [Lemma 1.18(2), p. 14](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=17); [§1.7, Theorem 1.19(1) and proof, pp. 17–18](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=20).
