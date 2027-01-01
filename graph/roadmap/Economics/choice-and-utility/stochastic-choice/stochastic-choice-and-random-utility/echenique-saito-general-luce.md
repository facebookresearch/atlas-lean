# Echenique–Saito general Luce model

The general Luce model allows zero choice probabilities on any menu. Among the alternatives in that menu's support the usual Luce ratio holds, and cyclical independence characterizes the common positive weights.

**Setting.** $X$ is finite and $\rho$ is a random choice rule on all nonempty $A\subseteq X$. Cyclical independence: for every $n\ge2$, alternatives $x_1,\dots,x_n$ and menus $A_1,\dots,A_n$ with $x_i,x_{i+1}\in A_i$ ($x_{n+1}=x_1$), if both $\rho(x_i,A_i)>0$ and $\rho(x_{i+1},A_i)>0$ for every $i$, then

$$
\prod_{i=1}^{n}\rho(x_i,A_i)=\prod_{i=1}^{n}\rho(x_{i+1},A_i).
$$

**Theorem (Echenique and Saito 2019).** $\rho$ satisfies cyclical independence if and only if there are a map $D$ assigning a nonempty subset $D(A)\subseteq A$ to each nonempty menu and a weight function $w:X\to(0,\infty)$ with

$$
\rho(x,A)=\frac{w(x)}{\sum_{y\in D(A)}w(y)}\ \ (x\in D(A)),\qquad \rho(x,A)=0\ \ (x\in A\setminus D(A)).
$$

With full support, $D(A)=A$ and the model is Luce's.

## Depends on

- [Random choice rule](random-choice-rule.md)
- [Luce choice axiom and the ratio-scale representation](luce-choice-axiom-ratio-scale.md)

## Proof depends on

None.

## Expansion

- Necessity: on each pair that is positive in the same menu, the probability ratio is the weight ratio; around a cycle the ratios telescope.
- Sufficiency: connect alternatives whenever both are chosen with positive probability from a common menu. Set a reference weight in each connected component and define other weights by products of odds along paths. Cyclical independence gives path and menu independence.
- Set $D(A)$ to the actual support and normalize the weights on each menu to recover the probabilities.

## Sources

- [General Luce model](https://doi.org/10.1007/s00199-018-1145-5) — Echenique, F. and Saito, K. (2019), Economic Theory 68, 811–826.
