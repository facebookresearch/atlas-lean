# Analyticity of radii-polynomial solutions validated at weight one

A radii-polynomial proof carried out in the unweighted space $\nu = 1$ persists to some weight $\nu > 1$ when the radii polynomials depend continuously on $\nu$, so the validated zero has geometrically decaying Fourier coefficients and the corresponding periodic functions are analytic on a strip.

For $\nu \ge 1$ let $X_\nu := \mathbb{R}^{k_1} \times (\ell^1_\nu)^{k_2}$ with the norm $\|x\|_{X_\nu} = \max(|x_1|, \dots, |x_{k_1}|, \|a_1\|_\nu, \dots, \|a_{k_2}\|_\nu)$, where $\ell^1_\nu$ is the weighted Fourier space of bi-infinite sequences. For $1 \le \nu \le \nu'$ one has $X_{\nu'} \subseteq X_\nu$ and $\|x\|_{X_\nu} \le \|x\|_{X_{\nu'}}$. Let $\bar{x}$ be a finitely supported approximate zero of a nonlinear map $F$, let $A$ be an injective linear operator, and let $T(x) = x - A F(x)$ be the Newton-like operator. Suppose that for every $\nu$ in an interval $[1, \nu_0)$ with $\nu_0 > 1$ one has bounds $Y = Y(\nu)$ and $Z(r) = Z(r, \nu)$ satisfying the componentwise inequalities (3.7) of Hungria–Lessard–Mireles James in $X_\nu$, with radii polynomials $p_j(r, \nu)$, $1 \le j \le k_1 + k_2$, as in their Definition 1, and with every coefficient of every $p_j(\cdot, \nu)$ a continuous function of $\nu$. Put $\mathcal{I}(\nu) := \bigcap_{j} \{ r > 0 : p_j(r, \nu) < 0 \}$.

**Theorem (Hungria–Lessard–Mireles James 2016, Proposition 3 and Remark 2).** Assume $\mathcal{I}(1) \ne \emptyset$ and let $r \in \mathcal{I}(1)$, so that $F$ has a unique zero $\tilde{x}$ with $\|\tilde{x} - \bar{x}\|_{X_1} \le r$. Then there exists $\nu > 1$ with $p_j(r, \nu) < 0$ for every $j$, and for such $\nu$ the zero $\tilde{x}$ lies in $X_\nu$ with

$$
\|\tilde{x} - \bar{x}\|_{X_\nu} \le r .
$$

Consequently each sequence component of $\tilde{x}$ belongs to $\ell^1_\nu$ for some $\nu > 1$, and the periodic function with these Fourier coefficients is analytic on a strip about the real axis (Hungria–Lessard–Mireles James 2016, Section 1).

## Depends on

- [Newton-like fixed-point operator and radii polynomials](../radii-polynomial-and-pde-cap/newton-like-operator-and-radii-polynomial.md)
- [Radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md)
- [Weighted Fourier convolution algebra and analyticity on strips](weighted-fourier-l1-nu-algebra-and-strips.md)

## Proof depends on

- [Radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md)

## Sources

- A. Hungria, J.-P. Lessard, and J. D. Mireles James, *Rigorous numerics for analytic solutions of differential equations: the radii polynomial approach*, Math. Comp. 85(299) (2016), 1427–1459, Section 1 (the analytic-strip consequence of a proof at $\nu = 1$), Section 3, Eqs. (3.7), (3.9)–(3.11), Definition 1, Remark 2, Proposition 2 and Proposition 3, [DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046).
