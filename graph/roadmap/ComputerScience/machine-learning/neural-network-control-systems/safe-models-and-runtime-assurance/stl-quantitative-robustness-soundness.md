# Soundness and perturbation margin of STL quantitative robustness

Strict positivity of the STL robustness $\rho(\varphi, \mathbf{x}, t) > 0$ certifies Boolean satisfaction $(\mathbf{x}, t) \models \varphi$, strict negativity certifies violation, and when all atomic predicates are $L$-Lipschitz, $\rho / L$ lower-bounds the $\ell_\infty$-distance to violation.

Let $\varphi$ be a bounded-horizon STL formula, let $\mathbf{x} : \mathbb{N} \to \mathbb{R}^n$ be a signal, and let $t \in \mathbb{N}$.

1. **Sign soundness.** $\rho(\varphi, \mathbf{x}, t) > 0 \implies (\mathbf{x}, t) \models \varphi$, and $\rho(\varphi, \mathbf{x}, t) < 0 \implies (\mathbf{x}, t) \not\models \varphi$ (the boundary $\rho = 0$ is inconclusive under negation).

2. **Robust perturbation tube.** Suppose every atomic predicate function $g : \mathbb{R}^n \to \mathbb{R}$ appearing in $\varphi$ is $L$-Lipschitz with respect to a norm $\|\cdot\|$ on $\mathbb{R}^n$ ($L > 0$), and $\rho(\varphi, \mathbf{x}, t) \in (0, +\infty)$ (for instance, $\varphi$ contains no $\top$ constant outside $\Box$/$\Diamond$ wrappers or evaluates to a finite positive margin; if $\rho = +\infty$, the margin is infinite). Then for every signal $\mathbf{y} : \mathbb{N} \to \mathbb{R}^n$ satisfying $\sup_{k \ge t} \|\mathbf{y}(k) - \mathbf{x}(k)\| < \rho(\varphi, \mathbf{x}, t) / L$, we have $\rho(\varphi, \mathbf{y}, t) > 0$ and hence $(\mathbf{y}, t) \models \varphi$.

**Proof outline.** Both (1) and the Lipschitz inequality $|\rho(\varphi, \mathbf{y}, t) - \rho(\varphi, \mathbf{x}, t)| \le L \sup_{k \ge t} \|\mathbf{y}(k) - \mathbf{x}(k)\|$ follow by structural induction on $\varphi$, using that negation preserves Lipschitz constant and finite $\min$ and $\max$ are $1$-Lipschitz in the supremum norm.

## Depends on

- [Signal Temporal Logic and quantitative robustness semantics](signal-temporal-logic-and-quantitative-robustness.md)

## Proof depends on

- [Signal Temporal Logic and quantitative robustness semantics](signal-temporal-logic-and-quantitative-robustness.md)

## Sources

- G. E. Fainekos and G. J. Pappas, *Robustness of temporal logic specifications for continuous-time signals*, Theoretical Computer Science 410(42) (2009), 4262–4291, Theorem 17. <https://doi.org/10.1016/j.tcs.2009.06.021>
- A. Donzé and O. Maler, *Robust satisfaction of temporal logic over real-valued signals*, FORMATS 2010, LNCS 6246, 92–106, Proposition 1. <https://doi.org/10.1007/978-3-642-15297-9_9>
