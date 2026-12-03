# Complementary partial alleviations are superadditive

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$, let $w_i(p)$ be the willingness to pay to alleviate catastrophe $i$ by probability $p \in [0, 1]$, so that $w_i(1) = w_i$, and let $B_i = (1 - w_i)^{1-\eta} - 1 \ge 0$, as in [willingness to pay to make a catastrophe less likely](willingness-to-pay-to-make-a-catastrophe-less-likely.md).

**Theorem.**

1. For every $p \in [0, 1]$,

    $$
    1 + (1 - w_i)^{1-\eta} = (1 - w_i(p))^{1-\eta} + (1 - w_i(1 - p))^{1-\eta}.
    $$

2. If $B_i > 0$ and $0 < p < 1$, then $w_i(p) + w_i(1 - p) > w_i$.
3. If $B_i = 0$, then $w_i(p) = 0$ for every $p \in [0, 1]$, so equality holds in part 2.

$B_i > 0$ holds exactly when $\lambda_i > 0$ and $\varphi_{i,1} > 0$ with positive probability: $B_i = \lambda_i(M_i - 1)/(\delta - \kappa(1-\eta))$ with $M_i = \mathbb{E}\, e^{(\eta-1)\varphi_{i,1}}$, by the proof of the Result 6 page.

**Proof.** By [willingness to pay to make a catastrophe less likely](willingness-to-pay-to-make-a-catastrophe-less-likely.md), $(1 - w_i(q))^{1-\eta} = 1 + qB_i$ for every $q \in [0, 1]$.

*Part 1.* Adding the cases $q = p$ and $q = 1 - p$ gives $2 + B_i = 1 + (1 + B_i)$, which is the claim.

*Part 3.* If $B_i = 0$, the same identity gives $(1 - w_i(q))^{1-\eta} = 1$, so $w_i(q) = 0$.

*Part 2.* Put $r = 1/(\eta - 1) > 0$, $a = pB_i > 0$ and $b = (1 - p)B_i > 0$, so that $a + b = B_i$. Then $u = 1 - w_i(p) = (1 + a)^{-r}$ and $v = 1 - w_i(1 - p) = (1 + b)^{-r}$ lie in $(0, 1)$, and $1 - w_i = (1 + a + b)^{-r}$. Since $a, b > 0$, we have $1 + a + b < (1 + a)(1 + b)$, and $x \mapsto x^{-r}$ is decreasing on $(0, \infty)$, so $(1 + a + b)^{-r} \ge (1 + a)^{-r}(1 + b)^{-r} = uv$. Also $1 + uv - u - v = (1 - u)(1 - v) > 0$. Hence $u + v < 1 + uv \le 1 + (1 - w_i)$, that is, $w_i(p) + w_i(1 - p) > w_i$.

So the willingness to pay to make a catastrophe less likely by $p$, plus that to make it less likely by $1 - p$, exceeds the willingness to pay to eliminate it. This is the single-catastrophe counterpart of the subadditivity of willingness to pay across catastrophes.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)
- [Willingness to pay to make a catastrophe less likely](willingness-to-pay-to-make-a-catastrophe-less-likely.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section IV.A.1 (Discrete Partial Alleviation): the identity

    $$
    1 + (1 - w_1(1))^{1-\eta} = (1 - w_1(p))^{1-\eta} + (1 - w_1(1-p))^{1-\eta}
    $$

    and the inequality $w_1(p) + w_1(1-p) > w_1(1)$ for $p \in (0, 1)$ (accepted manuscript, PDF pages 24–25, printed pages 22–23), which the source obtains from Result 1 and the convexity argument below equation (13) (PDF page 13, printed page 11). The source derives the identity by splitting the catastrophe into two Poisson types; here it follows from $B_i(p) = pB_i$. For the strict inequality, $B_i > 0$ is assumed here.
