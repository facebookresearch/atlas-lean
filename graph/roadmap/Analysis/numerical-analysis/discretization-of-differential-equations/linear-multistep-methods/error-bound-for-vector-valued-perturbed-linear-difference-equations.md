# Error bound for vector-valued perturbed linear difference equations

Let $d \ge 1$, let $\|\cdot\|$ be the Euclidean norm on $\mathbb{R}^d$, and for a real $d \times d$ matrix $M$ let $\|M\| = \max_{\|v\| = 1} \|Mv\|$ be the matrix norm subordinate to it. Let $k \ge 1$ and let $\rho(z) = \alpha_k z^k + \cdots + \alpha_0$, with real coefficients and $\alpha_k \ne 0$, satisfy the [root condition](root-condition.md), and let $\Gamma = \sup_l |\gamma_l|$ be the bound of the [coefficients of $1/(\alpha_k + \alpha_{k-1} z + \cdots + \alpha_0 z^k)$](bounded-coefficients-of-the-reciprocal-polynomial.md). Let $N \ge k$, let $B^*, \Lambda, E \ge 0$ and $\beta > 0$, and let the real $d \times d$ matrices $\beta_{j,m}$ and the vectors $\lambda_m \in \mathbb{R}^d$ satisfy

$$\|\beta_{k,m}\| + \|\beta_{k-1,m}\| + \cdots + \|\beta_{0,m}\| \le B^*, \qquad \|\beta_{k,m}\| \le \beta, \qquad \|\lambda_m\| \le \Lambda \qquad (0 \le m \le N).$$

Let $0 \le h < |\alpha_k| / \beta$. Then every solution $e_0, \dots, e_N \in \mathbb{R}^d$ of

$$\alpha_k e_{m+k} + \alpha_{k-1} e_{m+k-1} + \cdots + \alpha_0 e_m = h\bigl(\beta_{k,m} e_{m+k} + \cdots + \beta_{0,m} e_m\bigr) + \lambda_m \qquad (0 \le m \le N - k)$$

with $\|e_s\| \le E$ for $s = 0, \dots, k - 1$ satisfies

$$\|e_n\| \le K^* \exp(n h L^*) \qquad (0 \le n \le N),$$

where $\Gamma^* = \Gamma / (1 - h |\alpha_k|^{-1} \beta)$, $L^* = \Gamma^* B^*$, $A = |\alpha_k| + |\alpha_{k-1}| + \cdots + |\alpha_0|$ and $K^* = \Gamma^* (N\Lambda + AEk)$.

For $d = 1$ this is the [error bound for perturbed linear difference equations](error-bound-for-perturbed-linear-difference-equations.md).

## Depends on

- [Root condition](root-condition.md)
- [Bounded coefficients of the reciprocal of a root-stable polynomial](bounded-coefficients-of-the-reciprocal-polynomial.md)

## Proof depends on

None: the cited proof uses only the coefficients $\gamma_l$ of the statement and an induction on $n$, with $\|Mv\| \le \|M\|\,\|v\|$ in place of $|\beta e| = |\beta|\,|e|$.

## Sources

- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical Institute, University of Oxford, version of 2 March 2022, Section 3.4.2, Lemma 2 for the scalar difference equation (67) and its proof through (69)–(71), pp. 33–35, with the last paragraph of Section 1, p. 4, which states that everything in the notes extends in a straightforward way to the system (5) of Section 1, p. 2, with the Euclidean norm on $\mathbb{R}^m$. The matrix coefficients $\beta_{j,m}$ with the subordinate matrix norm (Section 1, p. 3) are this page's form of that extension. In (67) the last term on the left is printed $\alpha_0 e_0$; the proof uses $\alpha_0 e_m$, as stated here. <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
