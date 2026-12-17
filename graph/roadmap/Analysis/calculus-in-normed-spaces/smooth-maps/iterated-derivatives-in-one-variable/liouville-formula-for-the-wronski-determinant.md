# Liouville's formula for the Wronski determinant of a linear system

Let $n \ge 1$, let $I \subseteq \mathbb{R}$ be an open interval, and let $A : I \to \mathbb{R}^{n \times n}$ be [continuous](../../../../Topology/topological-spaces/continuous-map.md). Let $\phi_1, \ldots, \phi_n : I \to \mathbb{R}^n$ be [differentiable](../../frechet-derivatives/derivative-at-a-point.md) solutions of $x'(t) = A(t)\,x(t)$ on $I$, and write $W(t) = \det(\phi_1(t), \ldots, \phi_n(t))$ for the determinant of the matrix whose columns are $\phi_1(t), \ldots, \phi_n(t)$. Then, with $\int_s^t$ the [oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md), for all $s, t \in I$,

$$W(t) = W(s)\exp\left(\int_s^t \operatorname{tr} A(r)\,dr\right).$$

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Fréchet derivative at a point](../../frechet-derivatives/derivative-at-a-point.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Jacobi's formula when the derivative is a left multiple of the matrix](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/det-of-mul.md)

## Expansion

- Prove that if $a : I \to \mathbb{R}$ is continuous and $w : I \to \mathbb{R}$ is differentiable with $w'(t) = a(t)\,w(t)$ for every $t \in I$, then $w(t) = w(s)\exp\left(\int_s^t a(r)\,dr\right)$ for all $s, t \in I$ (stated without proof in Teschl, 2012, §3.4, p. 83).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=94), AMS Graduate Studies in Mathematics 140, §3.4, p. 83, (3.90) and Lemma 3.11 with its proof.
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the step locators follow its printed pages.
