# Newton-like fixed-point operator and radii polynomials

Given an approximate zero $\bar{x}$ of a map $F$ on an open subset of a product Banach sequence space $X$ and an injective linear smoothing operator $A$, this page defines the Newton-like operator $T(x) = x - A F(x)$ and its radii polynomials.

Let $k_1, k_2 \ge 0$ be integers and $\nu \ge 1$. Let $\ell^1_\nu := \{c = (c_k)_{k \in \mathbb{Z}} : \|c\|_\nu := \sum_{k \in \mathbb{Z}} |c_k| \nu^{|k|} < \infty\}$, and let $X := \mathbb{R}^{k_1} \times (\ell^1_\nu)^{k_2}$ with norm $\|x\|_X = \max(|x_1|, \dots, |x_{k_1}|, \|a_1\|_\nu, \dots, \|a_{k_2}\|_\nu)$, where an empty family contributes $0$. Let $U \subseteq X$ be open and let $\bar{x} \in U$ be finitely supported: each of its $k_2$ sequence components has only finitely many nonzero coefficients. Let $E$ be a real vector space, $F : U \to E$ a map, and $A : E \to \mathbb{R}^{k_1} \times (\mathbb{R}^{\mathbb{Z}})^{k_2}$ an **injective** linear map such that, for every $x \in U$, each of the $k_2$ sequence components $c$ of $A F(x)$ satisfies $\sum_{k \in \mathbb{Z}} |c_k| \nu^{|k|} < \infty$.

1. **Newton-like operator:** The **Newton-like operator** $T : U \to X$ is defined by

$$
T(x) := x - A F(x).
$$

2. **Component bounds and radii polynomials:** For every $x \in U$, let $DT(x) : X \to X$ be a bounded linear map that is the Fréchet derivative at $x$ of the extension of $T$ by $0$ outside $U$. Let $B(r) := \{x \in X : \|x\|_X \le r\}$ and $B_{\bar{x}}(r) := \bar{x} + B(r)$, and call $r$ **admissible** if $r \ge 0$ and $B_{\bar{x}}(r) \subseteq U$. Let $Y_j \in \mathbb{R}$ and polynomials $Z_j$ be given for $1 \le j \le k_1$, and for each of the $k_2$ sequence components $s$ let $Y_s \in \ell^1_\nu$, $Z_s(r) \in \ell^1_\nu$ for every $r$, $\overline{Y}_s \in \mathbb{R}$ and a polynomial $\overline{Z}_s$ be given. Suppose that

$$
|[T(\bar{x}) - \bar{x}]_j| \le Y_j, \qquad |[DT(\bar{x} + b) c]_j| \le Z_j(r) \qquad (1 \le j \le k_1),
$$

for every admissible $r$ and all $b, c \in B(r)$ in the second inequality; that the same two inequalities hold coefficientwise in every sequence component $s$ and at every $k \in \mathbb{Z}$, with $Y_s$ and $Z_s(r)$ in place of $Y_j$ and $Z_j(r)$; and that $\|Y_s\|_\nu \le \overline{Y}_s$ and $\|Z_s(r)\|_\nu \le \overline{Z}_s(r)$ for every admissible $r$. The **radii polynomials** are defined by

$$
p_j(r) := Z_j(r) - r + Y_j \quad (1 \le j \le k_1), \qquad p_s(r) := \overline{Z}_s(r) - r + \overline{Y}_s \quad \text{for each sequence component } s.
$$

## Sources

- A. Hungria, J.-P. Lessard, and J. D. Mireles James, *Rigorous numerics for analytic solutions of differential equations: the radii polynomial approach*, Math. Comp. 85(299) (2016), 1427–1459, Section 3, Eqs. (3.3)–(3.10), Definition 1, [DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046).
- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Section 3.3, Definitions 5–6 and Proposition 5, [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
