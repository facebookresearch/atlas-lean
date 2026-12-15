# Small-gain criterion for global stability of Hill-type gene networks

**Model.** Let $m\in\mathbb{R}^n$ be mRNA and $p\in\mathbb{R}^m$ protein concentrations in a regulatory network with additive (SUM-logic) regulation:

$$\dot m_i = -k_{m_i}m_i + \sum_j b_{ij}(p_j),\qquad \dot p_j = -k_{p_j}p_j + k_{d_{ji}}m_i,$$

where each regulation term is a Hill function, $b_{ij}(p_j) = \alpha_{ij}g(p_j)$ for an activator and $\alpha_{ij} - \alpha_{ij}g(p_j)$ for a repressor, with

$$g(p) = \frac{(p/\beta)^H}{1 + (p/\beta)^H},\qquad \beta > 0,\ H\ \text{the Hill coefficient}.$$

With $x = (m,p)$ this is a Lur'e system

$$\dot x = A_cx - B_c\,g(C_cx) + l,\qquad A_c = \begin{pmatrix}A & 0\\ D & C\end{pmatrix},\quad B_c = \begin{pmatrix}B\\ 0\end{pmatrix},\quad C_c = (0\ \ I_m),$$

where $A = \operatorname{diag}(-k_{m_i})$, $C = \operatorname{diag}(-k_{p_j})$, $D$ holds the translation constants, $B_{ij}\in\{0, -\alpha_{ij}, \alpha_{ij}\}$ encodes no regulation, activation ($+\alpha_{ij}g$ requires $B_{ij} = -\alpha_{ij}$) or repression ($\alpha_{ij} - \alpha_{ij}g$ requires $B_{ij} = \alpha_{ij}$), and $l$ collects the constant parts $\alpha_{ij}$ of repressor terms.

**Theorem (small-gain criterion).** Let all $k_{m_i}, k_{p_j} > 0$, all $\alpha_{ij} \ge 0$, all entries of $D$ be $\ge 0$, $\beta > 0$ and the real Hill coefficient $H \ge 1$. Let $\gamma$ be a constant with $0 \le \big(g(p+e) - g(p)\big)e \le \gamma e^2$ and $\lvert g(p+e) - g(p)\rvert \le \gamma\lvert e\rvert$ whenever $p \ge 0$ and $p + e \ge 0$, and let $x^\ast \in \mathbb{R}^{n+m}_{\ge0}$ be an equilibrium. Then:

1. $\gamma > 0$ and $A_c$ is Hurwitz.
2. The closed nonnegative orthant $\mathbb{R}^{n+m}_{\ge0}$ is forward invariant: every solution defined for all $t \ge 0$ with $x(0) \in \mathbb{R}^{n+m}_{\ge0}$ stays in it.
3. There is a symmetric positive definite $P$ with $A_c^{\mathsf T}P + PA_c + PB_cB_c^{\mathsf T}P + \gamma^2 C_c^{\mathsf T}C_c \prec 0$ if and only if $\sup_\omega\lVert G(i\omega)\rVert_2 < 1/\gamma$, where $G(s) = C_c(sI - A_c)^{-1}B_c$ and $\lVert\cdot\rVert_2$ is the induced Euclidean norm (the bounded-real lemma).
4. If these equivalent conditions hold, $x^\ast$ is globally exponentially stable relative to the orthant: there are $K, c > 0$ with $\lVert x(t) - x^\ast\rVert \le K e^{-ct}\lVert x(0) - x^\ast\rVert$ for all $t \ge 0$ and every solution defined for all $t \ge 0$ with $x(0) \in \mathbb{R}^{n+m}_{\ge0}$, and $x^\ast$ is the only equilibrium in the orthant.

The page assumes one sector constant $\gamma$ for $g$ on $[0,\infty)$ and states nothing about the existence of solutions.

## Remarks

The source's claims beyond the statement above. Methods, Lemma 1: "The system (7) is globally exponentially stable if the transfer function matrix $G(s) = C_c(sI - A_C)^{-1}B_c$ is strictly positive real". Methods, Remark 2: "While applying the small gain theorem, with the consideration of the sector parameter γ, we can get the sufficient and necessary condition: $\sup_\omega |G(j\omega)| < 1/\gamma$, $\omega \in \Re$. Since the necessary condition is not involved in the following control design, we ignore the proof here."

## Sources

- Y. Jin, M. Lindsey, *Stability analysis of genetic regulatory network with additive noises*, BMC Genomics 9 (Suppl. 1) (2008), S21, model (Eqs. 1–6) and Methods (Lemma 1, Eqs. 8–10, Remarks 1–2). <https://doi.org/10.1186/1471-2164-9-s1-s21> (PMCID: PMC2386064)
