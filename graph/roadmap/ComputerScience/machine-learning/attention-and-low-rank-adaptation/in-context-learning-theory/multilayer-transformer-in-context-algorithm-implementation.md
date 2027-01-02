# Multilayer transformers implement general in-context learning algorithms

Bai, Chen, Wang, Xiong, and Mei construct transformers with ReLU attention that approximately run ridge regression, gradient descent for generalized linear models, Lasso and convex risk minimization, and in-context algorithm selection on a prompt.

**Architecture and encoding.** The transformers are encoder-type (bidirectional) stacks of attention layers in which each head, on an input of $n$ columns, sums over all $n$ columns with the normalized ReLU activation $t \mapsto \mathrm{ReLU}(t)/n$ in place of softmax, optionally with ReLU MLP layers; "attention-only" means no MLP layers. A prompt of $N$ examples $(x_i, y_i)$ and a query $x_{N+1}$ is encoded as $n = N + 1$ columns $h_i = [x_i; y_i'; 0; 1; t_i]$ with $y_i' = y_i \mathbf{1}\{i \le N\}$ and $t_i = \mathbf{1}\{i \le N\}$ (normalizing by the number $N$ of examples instead of $n = N + 1$ amounts to rescaling each value map by $(N + 1)/N$), and the prediction $\hat{y}_{N+1}$ is read from the query column. Write $R = \max\{B_x B_w, B_y, 1\}$ for bounds $\|x_i\|_2 \le B_x$, $|y_i| \le B_y$.

1. **In-context ridge regression (Theorem 4).** For $\lambda \ge 0$ and $0 \le \alpha \le \beta$ with $\alpha + \lambda > 0$, $\kappa = (\beta + \lambda)/(\alpha + \lambda)$, $B_w > 0$ and $0 < \varepsilon < B_x B_w / 2$, there is an attention-only transformer with $L = \lceil 2\kappa \log(B_x B_w / (2\varepsilon)) \rceil + 1$ layers, at most $3$ heads per layer and weight norm at most $4R + 8(\beta + \lambda)^{-1}$ such that, on every prompt with $\alpha \le \lambda_{\min}(X^\top X / N) \le \lambda_{\max}(X^\top X / N) \le \beta$ and ridge solution $\|w_{\mathrm{ridge}}^\lambda\|_2 \le B_w / 2$, the query prediction error satisfies $|\hat{y}_{N+1} - \langle w_{\mathrm{ridge}}^\lambda, x_{N+1} \rangle| \le \varepsilon$.
2. **Generalized linear models, Lasso and convex losses (Theorems 7, 10 and 13).** Let $g \colon \mathbb{R} \to \mathbb{R}$ be nondecreasing and $C^2$, with $0 < L_g = \sup_t |g'(t)| < \infty$, and let $C_g > 0$ depend only on $R$ and the $C^2$ norm of $g$ on $[-R, R]$. For a GLM with this link and $w_{\mathrm{GLM}} = \arg\min_w \hat{L}_N(w)$, $\hat{L}_N(w) = N^{-1}\sum_i \ell(\langle x_i, w \rangle, y_i)$ with $\ell(t, y) = -yt + \int_0^t g(s)\, ds$, given $0 < \alpha < \beta$, $\kappa = \beta/\alpha$, $B_w, B_x > 0$, $\kappa_w = L_g B_x^2/\alpha + 1$ and $0 < \varepsilon < \min\{B_w/2, L_g B_w B_x\}$, there is an attention-only transformer with $L = \lceil 2\kappa \log(L_g B_w B_x/\varepsilon) \rceil + 1$ layers and $\tilde{O}(C_g^2 \kappa_w^2 \varepsilon^{-2})$ heads per layer such that, on every prompt with $\alpha \le \lambda_{\min}(\nabla^2 \hat{L}_N(w)) \le \lambda_{\max}(\nabla^2 \hat{L}_N(w)) \le \beta$ for all $\|w\|_2 \le B_w$ and $\|w_{\mathrm{GLM}}\|_2 \le B_w/2$, $|\hat{y}_{N+1} - g(\langle x_{N+1}, w_{\mathrm{GLM}} \rangle)| \le \varepsilon$ (Theorem 7). For the Lasso, given $\lambda_N \ge 0$, $\beta > 0$, $B_w > 0$ and $\varepsilon > 0$, there is a transformer with $L = \lceil \beta B_w^2/\varepsilon \rceil + 1$ layers, at most $2$ heads and MLP width $2d$ per layer such that, on every prompt with $\lambda_{\max}(X^\top X/N) \le \beta$ and $\|w_{\mathrm{lasso}}\|_2 \le B_w/2$, it outputs $\hat{y}_{N+1} = \langle x_{N+1}, \hat{w} \rangle$ with $\hat{L}_{\mathrm{lasso}}(\hat{w}) - \hat{L}_{\mathrm{lasso}}(w_{\mathrm{lasso}}) \le \varepsilon$ (Theorem 10); and transformers approximate gradient descent for convex losses whose derivative is approximable by sums of ReLUs (Theorem 13).
3. **In-context algorithm selection (Proposition 15 and Theorem 16).** A $3$-layer transformer maps the predictions of $K$ candidate predictors on a train-validation split of the prompt to a convex combination of those candidates whose validation loss is within $\gamma$ of the best (Proposition 15); for ridge regression with $K$ regularization levels this gives a transformer with $O(\log(1/\varepsilon))$ layers and $O(K)$ heads (Theorem 16).

The theorem numbers are those of the arXiv version, which this page cites; the proceedings number the results differently.

## Depends on

- [Ridge estimate](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Single-layer linear self-attention implements one step of gradient descent](linear-self-attention-implements-one-step-gd.md)
- [Normalized ReLU self-attention](normalized-relu-attention.md)
- [Uniform approximation by a bounded sum of ReLUs](relu-sum-approximability.md)
- [Positional encoding of a train–validation split](train-validation-position-indicator.md)

## Proof depends on

- [Ridge estimate](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Single-layer linear self-attention implements one step of gradient descent](linear-self-attention-implements-one-step-gd.md)
- [One ReLU attention head supplies the ridge-penalty update](ridge-penalty-attention-head.md)

## Expansion

1. **One-step ReLU attention for ridge and convex losses (Theorems 4 and 13).** Construct the heads that use the training indicators to aggregate the data-dependent gradient while excluding the query. Prove the one-step error bound for the update $w_{t+1} = w_t - \eta \nabla \hat{L}_N(w_t)$ with a loss derivative approximated by a ReLU sum. For squared loss, give the exact data-gradient update and combine it with the ridge-penalty head in the same attention layer. These constructions use attention alone.
2. **Proximal soft-thresholding for Lasso (Theorem 10).** Show that a width-$2d$ token-wise ReLU MLP implements the coordinatewise map $z\mapsto\operatorname{ReLU}(z-\tau)-\operatorname{ReLU}(-z-\tau)$, with $\tau=\eta\lambda_N$ for step size $\eta$ and Lasso penalty $\lambda_N$. Compose it with the squared-loss attention update to obtain one exact ISTA iteration.
3. **In-context validation and selection (Proposition 15 and Theorem 16).** Use the positional indicators to restrict candidate fitting to the training split and aggregate each candidate's holdout loss in one attention layer. Construct the selection layers that produce a convex combination supported on candidates within the specified tolerance of the best validation loss. Compose these operations with the training-split ridge fits at the candidate regularization levels.

## Sources

- Y. Bai, F. Chen, H. Wang, C. Xiong, and S. Mei, *Transformers as statisticians: provable in-context learning with in-context algorithm selection*, arXiv:2306.04637 (2023), Sections 2.1 and 2.2, Theorems 4, 7, 10, 13 and 16 and Proposition 15; published in Advances in Neural Information Processing Systems 36 (NeurIPS 2023). <https://arxiv.org/abs/2306.04637>
