# Third weight of the extended stack formula

With $(x)_r$ the falling factorial,
`extendedP3 k t` is

$$P_3(k,t) = \frac{2(k-t+1)_2}{(k+1)_4\,(k+2t)_3}\bigl(k^4 + (7t-6)k^3 + (15t^2-32t+13)k^2 +
(7t^3-44t^2+45t-12)k \;-\; 4t^4 - 18t^3 + 48t^2 - 30t + 4\bigr),$$

where $(k-t+1)_2 = (k-t+1)(k-t)$ is computed in `ℚ` and the other two falling factorials are
`Nat.descFactorial`, with Lean's convention that division by $0$ gives $0$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1.
