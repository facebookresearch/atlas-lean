# Occasionally binding constraints as linear complementarity problems

In the [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md), assume
Assumptions 1–3, and write $f_t$ for the unconstrained value of the first equation and $q$, $M$ as in Definition 1 there. The
[linear complementarity problem](linear-complementarity-problem.md) $(q, M)$ characterizes the solutions of the model with the bound.

1. Let $T \ge 1$, $x_0 \in \mathbb{R}^n$ and $y \in \mathbb{R}^T$, and let $(x_t)$ be the solution of the problem with news, so that (3) is replaced by (4) with $y_t$
    exogenous and $y_t = 0$ for $t > T$. Then $(x_t)$ is also a solution to the model with the bound if and only if $y$ solves the LCP $(q, M)$ and $f_t \ge 0$
    for all $t > T$.

2. Let $(x_t)$ be a solution to the model with the bound, which eventually escapes the bound. Then there is $T \ge 1$ with $x_{1,t} > 0$, and hence
    $f_t \ge 0$, for all $t > T$. For such a $T$ there is a unique $y \in \mathbb{R}^T$ that solves the LCP $(q, M)$ and for which $(x_t)$ is the unique
    solution of the problem with news.

*Proof.* The steps follow the source's Appendix D.2.

- *News solutions (Lemma 2 and equation (7)).* With $y_t = 0$ for $t > T$, Assumption 1 gives $x_{T+1} - \mu = F(x_T - \mu)$. Backward induction with
    $s_{T+1} = 0$ and $s_t = -(B + CF)^{-1}(Cs_{t+1} + I_{\cdot,1}y_t)$ gives $x_t - \mu = s_t + F(x_{t-1} - \mu)$ for $t \le T$. So the problem with news has a
    unique solution, linear in $x_0$ and $y$, and by linearity

    $$(x_{1,1}, \dots, x_{1,T})' = q + My .$$

- *Part 1, only if.* Let $(x_t)$ also solve the model with the bound. For $t > T$, $y_t = 0$ gives $x_{1,t} = f_t$, and $x_{1,t} = \max\{0, f_t\}$ forces $f_t \ge 0$.
    For $t \le T$, $y_t = x_{1,t} - f_t = \max\{0, f_t\} - f_t \ge 0$ and $x_{1,t}y_t = 0$, which is the source's variable $e_t$ of its equation (8) and
    Lemma 3, part 1. With the display above, $y \ge 0$, $q + My \ge 0$ and $y'(q + My) = 0$.

- *Part 1, if.* Let $y$ solve the LCP and $f_t \ge 0$ for $t > T$. Then $x_{1,t} = (q + My)_t \ge 0$ for $t \le T$, the products $y_tx_{1,t}$ are nonnegative and
    sum to $0$, so each is $0$, and $x_{1,t} = f_t \ge 0$ for $t > T$. As in the source's derivation of its equation (9): if $x_{1,t} > 0$ then $y_t = 0$ and
    $x_{1,t} = f_t = \max\{0, f_t\}$; if $x_{1,t} = 0$ then $f_t = -y_t \le 0$ and again $x_{1,t} = \max\{0, f_t\}$. The other equations and $x_t \to \mu$ hold by the
    problem with news, so $(x_t)$ is a solution to the model with the bound.

- *Part 2.* Since $x_t \to \mu$ and $\mu_1 > 0$, there is $T$ with $x_{1,t} > 0$, so $x_{1,t} = f_t$, for $t > T$. Put $y_t = x_{1,t} - f_t$ for $t \le T$. Then $(x_t)$
    satisfies the equations of the problem with news for $y$ and converges, so it is its unique solution (Lemma 2; Lemma 3, part 2), and $y$ solves the LCP
    by part 1. If $(x_t)$ also solves the problem with news for some $\tilde y$, then $\tilde y_t = x_{1,t} - f_t = y_t$ for $t \le T$ (Lemma 3, part 3). $\square$

The source states this as Theorem 1 of the main text, with $T \ge 0$ and $f(x_{t-1}, x_t, x_{t+1}, \varepsilon_t)$ for $f_t$, and proves it in Appendix D.2,
restated there for Problems 2 and 3 under Assumptions 1–3. Here $T \ge 1$, the case in which $y$ is a nonempty vector, and shocks are present
for finitely many periods through the augmented state, as in Appendix D.1. A solution to the model with the bound is a convergent path
satisfying its equations, as on the linked page.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)
- [Linear complementarity problem](linear-complementarity-problem.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Section 3, Theorem 1 (manuscript p.15), and from the author-hosted online appendix accompanying it, Appendix D.2, Lemmas 2–3, equations (6)–(9) and Theorem 1 (Restated) (appendix pp.20–23).
