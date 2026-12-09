# First weight of the extended stack formula

With $(x)_r = x(x-1)\cdots(x-r+1)$ the
falling factorial (`Nat.descFactorial`), `extendedP1 k t` is

$$P_1(k,t) = \frac{2(k-t+1)}{(k+1)_3\,(k+2t)_2}\bigl(k^3 + (4t-2)k^2 + (2t^2-4t+1)k
\;-\;2t^3-4t^2+4t\bigr),$$

with Lean's convention that division by $0$ gives $0$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1.
