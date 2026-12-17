# Global analytic solutions of linear systems on a simply connected domain

Let $D\subseteq\mathbb C$ be a simply connected domain. Suppose the entries of $A:D\to\mathbb C^{n\times n}$ and $b:D\to\mathbb C^n$ are holomorphic. For any $a\in D$ and $v\in\mathbb C^n$ there is a unique solution $w:D\to\mathbb C^n$ of

$$
w'(z)=A(z)w(z)+b(z),\qquad w(a)=v.
$$

Its Taylor series about $a$ converges to $w$ throughout the largest open disc centered at $a$ contained in $D$.

The steps of the proof are in [Proof steps for linear systems in the complex domain](linear-systems-in-the-complex-domain/README.md). In the pinned Mathlib, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` is the identity theorem on a connected open set.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof depends on

- [Solutions of a linear system on a whole disc](linear-systems-in-the-complex-domain/linear-system-on-a-disc.md)
- [Solutions of a linear system continue along every curve](linear-systems-in-the-complex-domain/continuation-of-solutions-of-a-linear-system.md)
- [Global extension of a continuable function element](../analytic-function-spaces/analytic-continuation-and-monodromy/global-extension-of-a-function-element.md): applied to each component.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, Theorem 4.7, its proof and the sentence following it, p. 130.
