# Insertion-only correspondence

Let `u` be an insertion-only turnstile stream over
`[n]` and `p : ℝ`. Then the frequency vector `x` of `u` is the frequency vector of the
stream of elements: each coordinate agrees with `AMS.freq`; its support size `‖x‖₀` is
`F₀`, the number of distinct elements; and `‖x‖ₚᵖ` is `Fₚ`, the real-exponent frequency
moment `∑ i, (freq i) ^ p` (H. Jowhari, M. Sağlam and G. Tardos, PODS 2011,
arXiv:1012.4889, Section 1, notation; the distinct-elements case is D. M. Kane, J. Nelson
and D. P. Woodruff, PODS 2010).

The sources take $p > 0$; the identity for arbitrary real $p$ (with $0^0 = 1$ and $0^p = 0$ for $p \neq 0$) is derived here.
