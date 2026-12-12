# Bernstein self-normalized bound for the vector-valued noise sum

Under the [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md), with probability at least $1-\delta$, simultaneously for every $t\ge1$,

$$
\left\lVert\sum_{i=1}^t x_i\eta_i\right\rVert_{Z_t^{-1}}\le
8\sigma\sqrt{d\log\!\left(1+\frac{tL^2}{d\lambda}\right)\log\!\left(\frac{4t^2}{\delta}\right)}
+4R\log\!\left(\frac{4t^2}{\delta}\right)=\beta_t.
$$

## Remarks

The source's claims beyond the statement above. After Theorem 2 it calls the result “a strengthened version of self-normalized tail inequality for vector-valued martingales when the magnitude and the variance of the noise are bounded,” and Appendix A.1 compares its $\widetilde O(\sigma\sqrt d+R)$ radius with the $\widetilde O(R\sqrt d)$ radius under an $R$-sub-Gaussian assumption (§4.2, p. 8; Appendix A.1, pp. 18–19). It also says, “We face a so-called heteroscedastic linear bandit problem,” and motivates weighted ridge regression to exploit non-uniform conditional-variance information (§4.1–4.3, pp. 7–9).

## Depends on

- [Bernstein self-normalized martingale data](bernstein-self-normalized-martingale-data.md)

## Proof depends on

- [Rank-one recursion for the self-normalized noise sum](rank-one-self-normalized-recursion.md)
- [Uniform bound for the stopped self-normalized cross term](stopped-self-normalized-cross-term-bound.md)
- [Uniform bound for the self-normalized quadratic noise term](self-normalized-quadratic-noise-bound.md)

## Expansion

On the event where the stopped cross-term and quadratic-term bounds both hold, use induction on $t$. The induction hypothesis makes every earlier stopping indicator equal to one, and the rank-one recursion gives $r_t^2\le3\beta_t^2/4+\beta_t^2/4$.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Theorem 2, first inequality in equation (3), and Appendix B.1, equations (35)–(37). [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
