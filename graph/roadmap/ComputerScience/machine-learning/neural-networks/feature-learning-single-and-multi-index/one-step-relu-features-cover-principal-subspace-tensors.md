# One-step ReLU features cover the symmetric tensors of the principal subspace

For a polynomial target that depends on an $r$-dimensional subspace $S^*$ and has an expected Hessian of rank $r$, the $2k$-th moment of the projected one-step features $\Pi^* g_n(w)$, flattened to a matrix, is bounded below by $(r d \kappa^2)^{-k}$ times the projection onto symmetric $k$-tensors on $S^*$, once $n \gtrsim d^2 r \kappa^2$ up to logarithmic factors and $d \gtrsim \kappa r^{3/2}$.

**Setting.** Let $d \ge r \ge 1$ and $n, p \ge 1$ be integers and $\varsigma \ge 0$. Let $f^* : \mathbb{R}^d \to \mathbb{R}$ be a polynomial of degree $p$ with $\mathbb{E}_{x \sim \mathcal{N}(0, I_d)}[f^*(x)^2] = 1$ such that:

- (Assumption 1) $f^*(x) = g(\langle x, u_1 \rangle, \dots, \langle x, u_r \rangle)$ for some $g : \mathbb{R}^r \to \mathbb{R}$ and linearly independent $u_1, \dots, u_r \in \mathbb{R}^d$; write $S^* = \mathrm{span}(u_1, \dots, u_r)$, the principal subspace, and $\Pi^*$ for the orthogonal projection onto it;
- (Assumption 2) $H = \mathbb{E}_x[\nabla^2 f^*(x)]$ has rank $r$; let $\kappa = \|H^\dagger\|_{\mathrm{op}} / \sqrt{r}$, where $H^\dagger$ is the pseudo-inverse.

Draw the sample $(x_i, y_i)_{i \le n}$ and define the one-step feature map $g_n(w)$ for unit vectors $w$ as in [One gradient step aligns ReLU features with the expected Hessian](one-gradient-step-aligns-relu-features-with-expected-hessian.md), with the same $\iota = C_\iota \log(nmd)$ and the same notion of high probability. For an integer $k \ge 1$ and a $2k$-tensor $A$ on $\mathbb{R}^d$, $\mathrm{Mat}(A)$ is the $d^k \times d^k$ matrix with entries $\mathrm{Mat}(A)_{(i_1, \dots, i_k), (j_1, \dots, j_k)} = A_{i_1 \dots i_k j_1 \dots j_k}$, and $\Pi_{\mathrm{Sym}^k(S^*)}$ is the orthogonal projection of $(\mathbb{R}^d)^{\otimes k} \cong \mathbb{R}^{d^k}$ onto the symmetric $k$-tensors supported on $S^*$. For symmetric positive semidefinite matrices, $A \succsim B$ means $A \succeq c B$ in the Loewner order for a constant $c > 0$ depending only on $p$ and $\varsigma$.

**Statement (Lemma 21).** For every $k \le p$ there is a constant $C$ such that, if $n \ge C d^2 r \kappa^2 \iota^{p+1}$ and $d \ge C \kappa r^{3/2}$, then with high probability over the sample,

$$
\mathrm{Mat}\Bigl(\mathbb{E}_w\bigl[(\Pi^* g_n(w))^{\otimes 2k}\bigr]\Bigr) \succsim (r d \kappa^2)^{-k} \, \Pi_{\mathrm{Sym}^k(S^*)},
$$

where the expectation is over $w$ uniform on the unit sphere $S^{d-1}$ with the sample fixed. Since the range of the left side consists of vectorized symmetric $k$-tensors supported on $S^*$, the source's proof reduces this to the bound $\mathbb{E}_w \langle T, (\Pi^* g_n(w))^{\otimes k} \rangle^2 \gtrsim (r d \kappa^2)^{-k}$ for every symmetric $k$-tensor $T$ supported on $S^*$ with $\|T\|_F = 1$.

The source states the lemma without the words "with high probability over the sample"; its proof rests on Lemma 20, which holds with high probability over the data.

## Proof outline

Write $g_n(w) = \frac{Hw}{\sqrt{2\pi}} + r(w)$. With high probability over the data, $\bigl(\mathbb{E}_w \|\Pi^* r(w)\|^j\bigr)^{1/j} \lesssim \sqrt{d \iota^{p+1}/n} + \sqrt{r^2/d^3}$ for $j \le 4p$ (Lemma 20, from the Hermite expansion of $g(w)$ and the concentration of $g_n$ around $g$). Expanding $\langle T, (\Pi^* g_n(w))^{\otimes k} \rangle$ binomially, Young's inequality gives $\mathbb{E} \langle T, (\Pi^* g_n)^{\otimes k} \rangle^2 \ge \frac{1}{2} \mathbb{E} \langle T, (Hw/\sqrt{2\pi})^{\otimes k} \rangle^2 - \mathbb{E}[\delta(w)^2]$. Cauchy–Schwarz and a moment comparison for $w$ uniform on the sphere bound $\mathbb{E}[\delta(w)^2]$ by $\frac{1}{4} \mathbb{E} \langle T, (Hw/\sqrt{2\pi})^{\otimes k} \rangle^2$ under the assumptions on $n$ and $d$. The main term is $\gtrsim d^{-k} \lambda_{\min}(H)^{2k} \|T\|_F^2 = (r d \kappa^2)^{-k}$, where $\lambda_{\min}(H)$ is the smallest nonzero singular value of $H$, since $\|H^\dagger\|_{\mathrm{op}} = \lambda_{\min}(H)^{-1} = \kappa \sqrt{r}$.

## Depends on

- [One gradient step aligns ReLU features with the expected Hessian](one-gradient-step-aligns-relu-features-with-expected-hessian.md)
- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)

## Proof depends on

- [One gradient step aligns ReLU features with the expected Hessian](one-gradient-step-aligns-relu-features-with-expected-hessian.md)

## Sources

- A. Damian, J. D. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Section 2.1 (Assumptions 1 and 2) and Appendix A.2.2 (Definition 19, Lemma 20, Lemma 21). <https://proceedings.mlr.press/v178/damian22a.html>
