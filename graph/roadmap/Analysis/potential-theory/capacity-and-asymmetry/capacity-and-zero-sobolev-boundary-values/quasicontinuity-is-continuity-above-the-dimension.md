# Quasicontinuity is continuity above the dimension

**Lemma (Kinnunen, §4.5, Remark 4.36, p. 117).** Let $n$ be a positive integer, let $n<p<\infty$, and let $v:\mathbb R^n\to\mathbb R$. Then $v$ is $p$-quasicontinuous if and only if it is continuous. Here $p$-quasicontinuity means that for every $\varepsilon>0$ there is an open set $G\subseteq\mathbb R^n$ with $\operatorname{cap}_p(G)<\varepsilon$ such that the restriction of $v$ to $\mathbb R^n\setminus G$ is continuous. For any $E\subseteq\mathbb R^n$, the whole-space Sobolev $p$-capacity $\operatorname{cap}_p(E)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|Dw|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ such that $w\ge 1$ almost everywhere on some open set containing $E$. Here $Dw$ is the weak gradient, and the infimum is $+\infty$ if there are no admissible functions.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Uniform lower bound for singleton Sobolev capacity](uniform-lower-bound-for-singleton-sobolev-capacity.md)

## Proof

Write $c=c(n,p)>0$ for the uniform singleton lower bound. If $x\in G$, every function admissible for $G$ is admissible for $\{x\}$, so $\operatorname{cap}_p(G)\ge\operatorname{cap}_p(\{x\})\ge c$. If $v$ is $p$-quasicontinuous, taking $\varepsilon=c$ therefore forces $G=\varnothing$, and the restriction in the definition is $v$ on all of $\mathbb R^n$. Conversely, $w=0$ is admissible for $\varnothing$ using the empty open set, so nonnegativity of the energy gives $\operatorname{cap}_p(\varnothing)=0$. If $v$ is continuous, taking $G=\varnothing$ for every $\varepsilon>0$ proves quasicontinuity.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Remark 4.36, p. 117](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=120); [§4.3, Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
