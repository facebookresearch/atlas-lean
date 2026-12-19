# Only the empty set has zero Sobolev capacity above the dimension

**Lemma (Kinnunen, §4.5, Remark 4.36, p. 117).** Let $n$ be a positive integer and $n<p<\infty$. For every $E\subseteq\mathbb R^n$, $\operatorname{cap}_p(E)=0$ if and only if $E=\varnothing$. Here $\operatorname{cap}_p(E)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|Dw|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ with $w\ge 1$ almost everywhere on some open set containing $E$. The symbol $Dw$ denotes the weak gradient; an empty admissible class has infimum $+\infty$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Uniform lower bound for singleton Sobolev capacity](uniform-lower-bound-for-singleton-sobolev-capacity.md)

## Proof

If $E$ contains a point $x$, every function admissible for $E$ is admissible for $\{x\}$. Taking infima and applying the singleton bound gives $\operatorname{cap}_p(E)\ge\operatorname{cap}_p(\{x\})>0$. For $E=\varnothing$, the open set in the admissibility condition can be empty, so $w=0$ has admissible energy zero. Since the energy is nonnegative, $\operatorname{cap}_p(\varnothing)=0$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Remark 4.36, p. 117](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=120); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
