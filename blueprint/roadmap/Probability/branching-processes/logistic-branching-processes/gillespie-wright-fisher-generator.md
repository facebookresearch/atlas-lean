# Gillespie Wright Fisher Generator

The **Gillespie–Wright–Fisher generator** with competition parameter `m`, selection parameters
`sp`, `sm`, offspring variances `vp`, `vm` and mutation parameters `θp`, `θm`: for `f : ℝ → ℝ`
and `w : ℝ`,

`L f (w) = (-((sp - vp) - (sm - vm)) w (1 - w) + θp (1 - w) - θm w) f'(w)`
`    + (m + vp w + vm (1 - w)) w (1 - w) / 2 · f''(w)`,

with `f'` and `f''` the first and second derivatives (`deriv`, `0` where a derivative does not
exist): the generator `b f' + σ² f'' / 2` of the equation `dW = b(W) dt + σ(W) dB` with
`b(w) = -((sp - vp) - (sm - vm)) w (1 - w) + θp (1 - w) - θm w` and
`σ²(w) = (m + vp w + vm (1 - w)) w (1 - w)`, the Gillespie–Wright–Fisher equation of Kern (2025,
Eq. (7.7)).
