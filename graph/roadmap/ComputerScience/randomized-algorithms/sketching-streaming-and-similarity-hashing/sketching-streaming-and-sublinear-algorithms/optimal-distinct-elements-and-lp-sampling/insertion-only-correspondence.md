# Insertion-only correspondence

Let `u` be an insertion-only turnstile stream over `[n]` and `p : ℝ`. Then the frequency vector `x` of `u` is the frequency vector of the stream of elements: each coordinate agrees with `AMS.freq`; its support size `‖x‖₀` is `F₀`, the number of distinct elements; and `momentPow x p` equals the real-exponent sum `∑ i, (AMS.freq i) ^ p` (using `a ^ 0 = 1` and `0 ^ p = 0` for `p ≠ 0`). For `p > 0` this sum is the norm-power `‖x‖ₚᵖ = Fₚ`; at `p = 0` it equals `n`, which is kept separate from `F₀ = ‖x‖₀`.

## Sources

- H. Jowhari, M. Sağlam and G. Tardos, PODS 2011, arXiv:1012.4889, Section 1, Definition 1 (restricts the norm-power formula to `p > 0` and handles zero separately); D. M. Kane, J. Nelson and D. P. Woodruff, PODS 2010, Section 1 (distinct-elements count `F₀`). The sum identity for arbitrary real `p` is derived here.
