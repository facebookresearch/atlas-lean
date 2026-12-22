# The holomorphic Jacobian on the real coordinate slice

Let $U\subseteq\mathbb C^n$ be open and $F:U\to\mathbb C^m$ holomorphic. Suppose $F(U\cap\mathbb R^n)\subseteq\mathbb R^m$, and denote the restriction by $F_{\mathbb R}:U\cap\mathbb R^n\to\mathbb R^m$. At every $p\in U\cap\mathbb R^n$ the real Jacobian of $F_{\mathbb R}$ equals the complex Jacobian of $F$:

$$\frac{\partial (F_{\mathbb R})_i}{\partial x_j}(p)=\frac{\partial F_i}{\partial z_j}(p)\qquad(1\le i\le m,\ 1\le j\le n).$$

In particular, the complex Jacobian has real entries at $p$. Both matrices have $m$ rows and $n$ columns. The real matrix here is **not** the $2m\times 2n$ real Jacobian of the unrestricted map.

## Depends on

- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): use the standard coordinate bases of the real slice and its real target.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the holomorphic differential $A=DF(p)$ is complex-linear, and its entries in the complex coordinate bases form the complex Jacobian.

## Proof depends on

- [Iterated Deriv comp line](../holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): in order one, the derivative at zero of $t\mapsto F(p+t e_j)$ is $Ae_j$, where $e_j$ is the $j$-th coordinate vector. Taking the limit along nonzero real $t$ yields the same column. Every such difference quotient for sufficiently small $t$ lies in $\mathbb R^m$ by the trace hypothesis, so the limit lies there too.
- [The Jacobian is the matrix of the derivative](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-eq-to-matrix-fderiv.md): the columns just computed show that $A$ maps real vectors to real vectors. For $h\in\mathbb R^n$, the expansion $F_{\mathbb R}(p+h)=F_{\mathbb R}(p)+Ah+o(\|h\|)$ is the restriction of the complex differentiability expansion. Thus the real differential of $F_{\mathbb R}$ is $A|_{\mathbb R^n}$, and its columns in the real bases are precisely the columns of $A$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=30), v4.5 (December 9, 2026), §1.3. The equality and the reality of the matrix entries are posed as an exercise in Exercise 1.3.3, printed p. 30, immediately after the definition of the holomorphic Jacobian.
- Pinned Mathlib, [differentiating a one-variable complex function along the real axis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/RealDeriv.lean#L96-L100): this gives the scalar restriction step; it does not assert the full rectangular-matrix statement or assume real-valued trace.
