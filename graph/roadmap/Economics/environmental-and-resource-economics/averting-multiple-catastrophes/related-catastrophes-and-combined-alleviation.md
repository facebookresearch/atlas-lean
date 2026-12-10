# Related catastrophes and combined alleviation

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$, let $\mu_i$ be the common law of the losses $\varphi_{i,n}$ of type $i$, and write $L_i(\theta) = \int e^{-\theta x}\, \mu_i(dx) \in (0, \infty]$, so that the type-$i$ term of $\kappa(\theta)$ is $\lambda_i(L_i(\theta) - 1)$ (a term with $\lambda_i = 0$ is $0$). Fix two types, $1$ and $2$, and numbers $p_1, p_2 \in [0, 1]$, and put $\Lambda = p_1\lambda_1 + p_2\lambda_2$.

If $\Lambda > 0$, let $\nu$ be the mixture

$$
\nu = \frac{p_1 \lambda_1}{\Lambda}\, \mu_1 + \frac{p_2 \lambda_2}{\Lambda}\, \mu_2 ,
$$

a probability measure on $[0, \infty)$. The *split model* has the types $3, \dots, N$ unchanged and three types in place of $1$ and $2$:

- type $a$, with rate $\Lambda$ and loss law $\nu$;
- type $1b$, with rate $(1 - p_1)\lambda_1$ and loss law $\mu_1$;
- type $2b$, with rate $(1 - p_2)\lambda_2$ and loss law $\mu_2$.

If $\Lambda = 0$, type $a$ has rate $0$ and contributes nothing.

**Theorem.**

1. The split model has the same cumulant-generating function as the original model, for every real $\theta$. Hence its welfare is the same, and for every set $S$ of the types $3, \dots, N$ the willingness to pay $w_S$ is the same.
2. The policy that alleviates type $1$ by $p_1$ and type $2$ by $p_2$, replacing $\lambda_1$ by $(1 - p_1)\lambda_1$ and $\lambda_2$ by $(1 - p_2)\lambda_2$, gives the same cumulant-generating function as eliminating type $a$ in the split model. So its willingness to pay is the willingness to pay $w_a$ to eliminate type $a$ in the split model.
3. In particular, with $p_1 = p_2 = 1$, the two types $1$ and $2$ may be replaced by the single type $a$ of rate $\lambda_1 + \lambda_2$ and loss law

    $$
    \frac{\lambda_1}{\lambda_1 + \lambda_2}\mu_1 + \frac{\lambda_2}{\lambda_1 + \lambda_2}\mu_2
    $$

    (when $\lambda_1 + \lambda_2 > 0$), and $w_a = w_{\{1, 2\}}$.

So the results for which catastrophes to avert, the additivity of utility-based benefits and the hurdle rules all apply with a policy that acts on several catastrophe types at once treated as a single type.

**Proof.** *The mixture identity.* Let $c_1, c_2 \ge 0$, $\rho = c_1\mu_1 + c_2\mu_2$ and $f \ge 0$ measurable. For a nonnegative simple function $\varphi = \sum_k a_k \chi_{A_k}$ with disjoint measurable $A_k$, the [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md) is

$$
\sum_k a_k \rho(A_k) = c_1 \sum_k a_k \mu_1(A_k) + c_2 \sum_k a_k \mu_2(A_k) = c_1 \int \varphi\, d\mu_1 + c_2 \int \varphi\, d\mu_2
$$

in $[0, \infty]$. Choose [simple functions $\varphi_0 \le \varphi_1 \le \cdots$ increasing to $f$](../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md). By [monotone convergence](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md) for each of $\rho$, $\mu_1$ and $\mu_2$, $\int f\, d\rho = \sup_n \int \varphi_n\, d\rho$, and $\sup_n$ of $c_1 \int \varphi_n\, d\mu_1 + c_2 \int \varphi_n\, d\mu_2$, a sum of two nondecreasing sequences in $[0, \infty]$, is $c_1 \int f\, d\mu_1 + c_2 \int f\, d\mu_2$. So $\int f\, d\rho = c_1 \int f\, d\mu_1 + c_2 \int f\, d\mu_2$. With $f(x) = e^{-\theta x}$ and $\Lambda > 0$ this gives

$$
\Lambda \big( L_\nu(\theta) - 1 \big) = p_1\lambda_1 \big( L_1(\theta) - 1 \big) + p_2\lambda_2 \big( L_2(\theta) - 1 \big) \qquad \text{in } (-\infty, +\infty],
$$

where $L_\nu(\theta) = \int e^{-\theta x}\, \nu(dx)$. Both sides are $+\infty$ exactly when some $p_i\lambda_i > 0$ has $L_i(\theta) = \infty$. A term with $p_i\lambda_i = 0$ is $0$ on both sides.

*Part 1.* The type-$a$, type-$1b$ and type-$2b$ terms of the split model's cumulant-generating function add up to

$$
\Lambda(L_\nu(\theta) - 1) + (1 - p_1)\lambda_1(L_1(\theta) - 1) + (1 - p_2)\lambda_2(L_2(\theta) - 1) = \lambda_1(L_1(\theta) - 1) + \lambda_2(L_2(\theta) - 1)
$$

by the mixture identity. This is the sum of the type-$1$ and type-$2$ terms of the original model. All other terms agree. The welfare formula and the defining equation of willingness to pay on the model page involve the model only through its cumulant-generating function at $1 - \eta$, so welfare and every $w_S$ with $S \subseteq \{3, \dots, N\}$ coincide.

*Part 2.* Eliminating type $a$ in the split model leaves the terms

$$
(1 - p_1)\lambda_1(L_1(\theta) - 1) + (1 - p_2)\lambda_2(L_2(\theta) - 1)
$$

for types $1b$ and $2b$, together with the unchanged terms of types $3, \dots, N$. That is the cumulant-generating function of the original model after the policy. By part 1, the welfare before the policy is also the same in both descriptions. So the willingness to pay for the policy, defined as on the model page by equating welfare, equals $w_a$.

*Part 3.* With $p_1 = p_2 = 1$, types $1b$ and $2b$ have rate $0$ and drop out, and eliminating type $a$ is the policy that eliminates types $1$ and $2$. So $w_a = w_{\{1, 2\}}$ by part 2.

The split model is a valid instance of the model page: its losses are nonnegative, identically distributed within each type, and may be taken independent of each other and of the counting processes.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)
- [Willingness to pay to make a catastrophe less likely](willingness-to-pay-to-make-a-catastrophe-less-likely.md)

## Proof depends on

- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Approximation of nonnegative measurable functions by simple functions](../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section IV.B (Related Catastrophes): the bundled catastrophe of rate $\lambda_1 + \lambda_2$ with a mixture loss distribution, equations (23) and (24) describing the same CGF, footnote 17, and the four-type construction for a single policy that alleviates two types by different probabilities (accepted manuscript, PDF pages 27–29, printed pages 25–27). The source's footnote 17 justifies the bundling by superposition of independent Poisson processes; the statement here is the identity of cumulant-generating functions, which is all that welfare and willingness to pay depend on.
