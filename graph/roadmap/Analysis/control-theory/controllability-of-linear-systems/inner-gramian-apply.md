# Quadratic form of the Gramian

Let $E$ and $U$ be complete real inner product spaces, $A : E \to E$ and $B : U \to E$ bounded linear maps, $T \in \mathbb{R}$, and $W_T$ the [controllability Gramian](gramian.md). For every $\eta \in E$,

$$\langle \eta, W_T \eta \rangle = \int_0^T \lVert B^* e^{sA^*} \eta \rVert^2 \, ds.$$

In particular $\langle \eta, W_T \eta \rangle \ge 0$ for $T \ge 0$. This is Coron, *Control and Nonlinearity* (AMS 2007), Remark 1.12, for time-invariant systems.

## Background

- [Controllability Gramian](gramian.md): the definition, integrated against $\eta$ under the integral sign.
