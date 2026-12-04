# Future loss of a two-state life contract

For a force of interest `δ`, a death benefit
`b`, a survival payment rate `g`, a premium rate `π`, a term `n` and an endowment `E`, the future
loss at time `t` of a life that dies at time `x` is the sum `L_t(x)` of the discounted death benefit
`e^{-∫ₜˣ δ} b(x)` if `x ≤ n` (else `0`), the discounted survival payments less premiums
`∫ₜ^{min(x, n)} e^{-∫ₜˢ δ} (g(s) - π(s)) ds`, and the discounted endowment `e^{-∫ₜⁿ δ} E` if
`x > n` (else `0`): a death at the term, `x = n`, earns the death benefit and not the endowment.
The integrals are oriented interval integrals, and the formula is read for all real `t` and `x`;
for `0 ≤ t ≤ n` and `x > t` it is the present value at `t` of the benefits less the premiums paid
from `t` on.

## Sources

- the policies with continuous cash flows of D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life Contingent Risks*, Cambridge University Press, Chapter 7.
