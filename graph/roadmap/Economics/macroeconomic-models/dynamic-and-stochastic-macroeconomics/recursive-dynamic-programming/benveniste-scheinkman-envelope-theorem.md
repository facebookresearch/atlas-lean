# Benveniste–Scheinkman envelope theorem

A concave value function bounded below near an interior state by a concave differentiable support function matching it at that state is differentiable there, with gradient equal to the partial derivative of the period return with respect to the state.

Let $X \subseteq \mathbb{R}^\ell$ be convex, let $v : X \to \mathbb{R}$ be concave, and let $x_0 \in \operatorname{int}(X)$.

**Theorem (Benveniste–Scheinkman 1979; Stokey–Lucas–Prescott Theorems 4.10–4.11).**

1. **Support-function differentiability (Theorem 4.10):** Suppose there exist an open neighborhood $D \subseteq \operatorname{int}(X)$ of $x_0$ and a concave function $W : D \to \mathbb{R}$ that is differentiable on $D$ such that $W(x) \le v(x)$ for all $x \in D$ and $W(x_0) = v(x_0)$. Then $v$ is differentiable at $x_0$ and $Dv(x_0) = DW(x_0)$.
2. **Dynamic-programming envelope formula (Theorem 4.11):** In a strictly concave [dynamic programming problem](concavity-and-monotonicity-of-the-value-function.md) where $F$ is continuously differentiable on $\operatorname{int}(A)$, if $x_0 \in \operatorname{int}(X)$ and the unique optimal choice $g(x_0)$ satisfies $g(x_0) \in \operatorname{int}(\Gamma(x_0))$, then $v$ is continuously differentiable at $x_0$ with

    $$
    Dv(x_0) = D_1 F\bigl(x_0, g(x_0)\bigr).
    $$

**Proof sketch.** By convex analysis (Rockafellar Theorems 23.4 and 25.1), a concave function on an open set has a nonempty superdifferential at $x_0$ and is differentiable at $x_0$ iff its superdifferential is a singleton. Any supergradient $p$ of $v$ at $x_0$ satisfies $p \cdot (x - x_0) \ge v(x) - v(x_0) \ge W(x) - W(x_0)$ on $D$, so $p$ is also a supergradient of $W$ at $x_0$; differentiability of $W$ pins down $p = DW(x_0)$, yielding part 1. For part 2, $W(x) = F(x, g(x_0)) + \beta v(g(x_0))$ is defined, concave, and differentiable on a neighborhood of $x_0$, and continuity of $x \mapsto D_1 F(x, g(x))$ yields $C^1$ regularity.

## Depends on

- [Concavity and monotonicity of the Bellman value function](concavity-and-monotonicity-of-the-value-function.md)

## Proof depends on

- [Concavity and monotonicity of the Bellman value function](concavity-and-monotonicity-of-the-value-function.md)
- [Convexity via the tangent-plane inequality](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convex-on-iff-forall-le-add-fderiv-withi.md)

## Sources

- L. M. Benveniste and J. A. Scheinkman, "On the Differentiability of the Value Function in Dynamic Models of Economics", *Econometrica* 47(3):727–732, 1979, [doi:10.2307/1910417](https://doi.org/10.2307/1910417), Theorem 1 (pp. 727–729).
- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 4.2, Theorems 4.10–4.11 (pp. 84–86).
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970, [doi:10.1515/9781400873173](https://doi.org/10.1515/9781400873173), Section 23 (Theorem 23.4) and Section 25 (Theorem 25.1).
