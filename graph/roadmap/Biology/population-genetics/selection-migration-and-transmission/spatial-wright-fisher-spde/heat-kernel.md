# Heat Kernel

The one-dimensional heat kernel `p_t(x) = exp(-x ^ 2 / (2t)) / √(2πt)`, with junk value `0` at
`t = 0` where the kernel is singular. The mild equation only sees it for `s < t`, where it agrees
with the paper's formula (at and beyond the diagonal the totalized value is `0`, so the integrands
vanish there). Barnes, Mytnik and Sun (Probab. Theory Related Fields 194, 2026, eq. (1.6)) define
`p_t(x) = e^{-x²/(2t)} / √(2πt)` for `t > 0`.
