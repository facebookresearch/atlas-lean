# Compact support after a capacitary cutoff

**Lemma.** Let $n\ge 1$ be an integer, let $1<p<\infty$, and let $\Omega\subseteq\mathbb R^n$ be open. For a set $A\subseteq\mathbb R^n$, its [inhomogeneous Sobolev capacity](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md), denoted by $\operatorname{Cap}_p(A)$, is the infimum of the energies

$$
\int_{\mathbb R^n} (|h|^p+|\nabla h|^p)\,dx
$$

over real $h\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. Here $\nabla h$ is the weak gradient with Euclidean length, and the infimum of an empty class is $+\infty$.

Let $u\in W^{1,p}(\mathbb R^n)$ be nonnegative, bounded, and zero outside a compact set $K_0\subseteq\mathbb R^n$. Assume that $u$ is [$p$-quasicontinuous](../../quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md): for every $a>0$ it is finite and continuous on the complement of some open set of $p$-capacity less than $a$. Assume also that $\operatorname{Cap}_p(\{x\in\mathbb R^n\setminus\Omega:u(x)\ne 0\})=0$.

For every $\delta>0$ and $0<\varepsilon<1$ there are a real $\eta\in W^{1,p}(\mathbb R^n)$ and a compact set $K\subseteq\Omega$ such that $0\le\eta\le 1$ almost everywhere,

$$
\int_{\mathbb R^n} (|\eta|^p+|\nabla\eta|^p)\,dx<\delta,
$$

and $(1-\eta)\max\{u-\varepsilon,0\}$ vanishes almost everywhere on $\mathbb R^n\setminus K$.

**Proof.** Choose an open set $O$ of capacity less than $\delta$ on whose complement $u$ is continuous. Set $E=\{x\in\mathbb R^n\setminus\Omega:u(x)\ne 0\}$. Countable subadditivity gives $\operatorname{Cap}_p(O\cup E)\le\operatorname{Cap}_p(O)<\delta$. Using bounded admissible functions, choose $\eta$ of energy less than $\delta$, with $0\le\eta\le 1$ almost everywhere and $\eta=1$ almost everywhere on an open neighborhood $G$ of $O\cup E$.

For each $x\in(\mathbb R^n\setminus\Omega)\setminus G$, one has $u(x)=0$. Since $u$ is continuous on $\mathbb R^n\setminus G$, there is an open ball $B_x$ centered at $x$ on which $\max\{u-\varepsilon,0\}$ is zero off $G$. The product therefore vanishes almost everywhere on the open set $U=G\cup\bigcup_{x\in(\mathbb R^n\setminus\Omega)\setminus G}B_x$, which contains the complement of $\Omega$. The product is also zero almost everywhere off $K_0$, so $K=K_0\setminus U$ is the required compact subset of $\Omega$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Inhomogeneous Sobolev capacity](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md)
- [Sobolev quasicontinuity](../../quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Sobolev capacity is an outer measure](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md): subadditivity bounds the capacity of the union of the two exceptional sets.
- [Bounded test functions for Sobolev capacity](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/bounded-test-functions-for-sobolev-capacity.md): the capacity can be tested by functions between zero and one that equal one almost everywhere on an open neighborhood.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Theorem 4.34, proof step (2), p. 115](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=118) for the cutoff and its support; [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), [Remark 4.2, p. 93](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=96), and [Theorem 4.4, pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97) for capacity and admissible functions; [§4.3, Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110) for quasicontinuity.
