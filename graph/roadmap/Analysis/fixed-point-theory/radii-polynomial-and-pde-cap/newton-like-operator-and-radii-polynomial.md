# Newton-like fixed-point operator and radii polynomials

Given a nonlinear map $F$ on a product Banach sequence space $X$, a numerical approximation $\bar{x}$, and an injective linear smoothing operator $A$ approximating $DF(\bar{x})^{-1}$, the Newton-like operator $T(x) = x - A F(x)$ and its radii polynomials $p_j(r) = Z_j(r) - r + Y_j$ reduce contractivity on $\overline{B_{\bar{x}}(r)}$ to finite polynomial inequalities.

Let $\nu \ge 1$, let $\ell^1_\nu := \{c = (c_k)_{k \in \mathbb{Z}} : \|c\|_\nu := \sum_{k \in \mathbb{Z}} |c_k| \nu^{|k|} < \infty\}$ (Hungria–Lessard–Mireles James 2016, Eqs. (1.1)–(1.2)), let $X = X_\nu^{k_1, k_2} := \mathbb{R}^{k_1} \times (\ell^1_\nu)^{k_2}$ with norm $\|x\|_X = \max(|x_1|, \dots, |x_{k_1}|, \|a_1\|_\nu, \dots, \|a_{k_2}\|_\nu)$, let $\bar{x} \in X$ be a finite-dimensional approximate zero of a nonlinear map $F$ on $X$, and let $A$ be an **injective** linear smoothing operator such that $A F(x) \in X$ on a neighborhood of $\bar{x}$.

1. **Newton-like operator (Hungria–Lessard–Mireles James 2016, Eq. (3.5)):** The **Newton-like operator** $T : U \subseteq X \to X$ is defined by

$$
T(x) := x - A F(x).
$$

Because $A$ is injective, $T(x) = x$ if and only if $F(x) = 0$.

2. **Component bounds and radii polynomials (Hungria–Lessard–Mireles James 2016, Eqs. (3.6)–(3.10), Definition 1):** Let $B(r) := \{x \in X : \|x\|_X \le r\}$ and $B_{\bar{x}}(r) := \bar{x} + B(r)$. Suppose component bounds $Y = (Y_1, \dots, Y_{k_1+k_2})$ and $Z(r) = (Z_1(r), \dots, Z_{k_1+k_2}(r))$ ($Y_j, Z_j(r) \in \mathbb{R}$ for $1 \le j \le k_1$, and $Y_j, Z_j(r) \in \ell^1_\nu$ for $k_1 + 1 \le j \le k_1 + k_2$) satisfy

$$
|[T(\bar{x}) - \bar{x}]_j| \le Y_j, \qquad \sup_{b, c \in B(r)} |[DT(\bar{x} + b) c]_j| \le Z_j(r) \qquad (1 \le j \le k_1),
$$

with analogous componentwise inequalities in $\ell^1_\nu$ for $k_1 + 1 \le j \le k_1 + k_2$, and upper bounds $\overline{Y}_j \ge \|Y_j\|_\nu$, $\overline{Z}_j(r) \ge \|Z_j(r)\|_\nu$ (polynomial in $r$ when $F$ has polynomial nonlinearities). The **radii polynomials** $\{p_j\}_{j=1}^{k_1+k_2}$ are defined by

$$
p_j(r) := Z_j(r) - r + Y_j \quad (1 \le j \le k_1), \qquad p_j(r) := \overline{Z}_j(r) - r + \overline{Y}_j \quad (k_1 + 1 \le j \le k_1 + k_2).
$$

*Formalization note.* The declaration takes the injectivity of $A$ as a hypothesis but does not state that $T(x) = x$ exactly when $F(x) = 0$.

## Sources

- A. Hungria, J.-P. Lessard, and J. D. Mireles James, *Rigorous numerics for analytic solutions of differential equations: the radii polynomial approach*, Math. Comp. 85(299) (2016), 1427–1459, Section 3, Eqs. (3.3)–(3.10), Definition 1, [DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046).
- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Section 3.3, Definitions 5–6 and Proposition 5, [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
