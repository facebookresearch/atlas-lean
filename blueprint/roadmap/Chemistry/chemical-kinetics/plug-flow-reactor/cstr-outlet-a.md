# Cstr Outlet A

The stirred-tank outlet concentration of `A` is `(u - √(u² - 4 * q * cAf)) / (2 * q)`,
where `q = τ * k` and `u = 1 + q * (cAf + cBf)`. The value is `0` when `τ * k = 0`, and
the real square root uses the convention `√y = 0` for `y ≤ 0`.
