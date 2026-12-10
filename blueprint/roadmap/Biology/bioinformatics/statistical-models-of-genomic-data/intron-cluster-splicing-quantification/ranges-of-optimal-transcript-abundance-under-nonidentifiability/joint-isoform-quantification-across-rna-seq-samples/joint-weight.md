# Joint Weight

For a full state `((γ, E, Z), α, β)`, the product
`∏_d ENNReal.ofReal (if E d then γ else 1 − γ) · ∏_d P(Z^{(d)} | τ^{(d)}) · ∏_r L r (Z r)`,
where `τ^{(d)} = α` if `E d` and `β d` otherwise, and `P(Z^{(d)} | τ^{(d)})` is
`categoricalSeqKernel` evaluated at the origins of sample `d`; `L r j` is the generative
likelihood of the observed read `r` under isoform `j`.
