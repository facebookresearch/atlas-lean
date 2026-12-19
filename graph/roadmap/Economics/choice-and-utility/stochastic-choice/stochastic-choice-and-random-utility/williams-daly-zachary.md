# Williams–Daly–Zachary theorem

The Williams–Daly–Zachary theorem identifies additive random utility choice probabilities with the gradient of expected maximum utility, the social surplus function, which is convex and translation equivariant.

**Setting.** There are $n\ge2$ alternatives, $U_i=v_i+\varepsilon_i$ with $v\in\mathbb{R}^n$, and $\varepsilon$ has an absolutely continuous distribution on $\mathbb{R}^n$ with $\mathbb{E}|\varepsilon_i|<\infty$ for each $i$. Let $P_i(v)=\Pr(U_i>U_j\ \forall j\ne i)$.

**Theorem (Williams 1977; Daly and Zachary; McFadden 1981).** The surplus function

$$
S(v)=\mathbb{E}\Bigl[\max_{1\le i\le n}(v_i+\varepsilon_i)\Bigr]
$$

is finite, convex and differentiable on $\mathbb{R}^n$, satisfies $S(v+\alpha\mathbf{1})=S(v)+\alpha$ for $\alpha\in\mathbb{R}$, and

$$
\frac{\partial S}{\partial v_i}(v)=P_i(v),\qquad i=1,\dots,n .
$$

**Remark.** McFadden (1981) proves a converse: a translation-equivariant, suitably differentiable $S$ whose gradient lies in the simplex and whose higher mixed partials satisfy alternating sign conditions is the surplus function of some additive random utility model.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Expansion

- Pointwise, $v\mapsto\max_i(v_i+\varepsilon_i)$ is convex, 1-Lipschitz and translation equivariant; integrability makes $S$ finite and these properties pass to the expectation.
- Absolute continuity makes ties null, so for almost every $\varepsilon$ the pointwise maximum is differentiable at $v$ with gradient the indicator of the maximizing index.
- Dominated convergence, using the Lipschitz bound, exchanges derivative and expectation and gives $\nabla S=P$.

## Sources

- [On the Formation of Travel Demand Models and Economic Evaluation Measures of User Benefit](https://doi.org/10.1068/a090285) — Williams, H. C. W. L. (1977), Environment and Planning A 9, 285–344.
- McFadden, D. (1981), Econometric models of probabilistic choice, in Manski and McFadden (eds.), Structural Analysis of Discrete Data with Econometric Applications, MIT Press. Related record (review of the volume): [Structural Analysis of Discrete Data with Econometric Applications](https://doi.org/10.2307/1269507).
