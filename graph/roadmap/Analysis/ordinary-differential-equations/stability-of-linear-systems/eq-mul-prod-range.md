# Closed form of a scalar recursion with time-varying multipliers

Let `x a : ℕ → ℝ`
satisfy `x (k + 1) = a k * x k` for every `k`. Then, for every `k`,

`x k = x 0 * ∏ j ∈ range k, a j`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), proof of Lemma 4.1 (the formula `I(k) = ∏_{i=0}^{k-1} f(i) I_0`). https://doi.org/10.48550/arXiv.2011.00790
