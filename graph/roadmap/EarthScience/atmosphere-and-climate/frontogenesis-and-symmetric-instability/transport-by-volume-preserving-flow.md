# Transport by a bounded volume-preserving flow

Let $0<T<\infty$ and let $V$ be an essentially bounded velocity on $(0,T)\times\mathbb R^3$. Suppose every spatial slice is distributionally divergence-free and locally of bounded variation, meaning that its distributional first derivatives are locally finite measures. Let $\Phi:[0,T)\times\mathbb R^3\to\mathbb R^3$ be locally bounded and Borel. Suppose that each $\Phi_t$ preserves Lebesgue measure and that, for almost every $X$, the path $t\mapsto\Phi_t(X)$ is Lipschitz, starts at $X$ and satisfies $\partial_t\Phi_t(X)=V(t,\Phi_t(X))$ almost everywhere in time.

For $1<p<\infty$, let $v_0\in L^p(\mathbb R^3)$ be real and supported in $B(0,R)$, $R>0$. Then the pushforward $(\Phi_t)_\#(v_0\,dX)$ of this finite signed measure has density $v_t$ for every $0\le t<T$, with

$$
\|v_t\|_{L^p}\le\|v_0\|_{L^p},\qquad
\operatorname{supp}v_t\subseteq\overline B(0,R+T\|V\|_{L^\infty}).
$$

The curve is weakly continuous in $L^p$ on $[0,T)$ and solves the continuity equation: for every $\psi\in C_c^1([0,T)\times\mathbb R^3)$,

$$
\int_0^T\!\int_{\mathbb R^3} v_t(\partial_t\psi+V\cdot\nabla_X\psi)\,dX\,dt
+\int_{\mathbb R^3}v_0(X)\psi(0,X)\,dX=0.
$$

## Depends on

- [Bounded variation](../../../Analysis/function-spaces/variational-and-total-variation-regularization/multidimensional-total-variation-and-bv-space.md) on balls, component by component
- [Pushforward of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)

## Proof depends on

- [Integral representation of the dual of $L^p$](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-lp-interior.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, Lemma 2.8(i)–(iv) for the flow hypotheses and Lemma 2.10, pp. 12–13, including the norm estimate in its proof, for finite $p$.
