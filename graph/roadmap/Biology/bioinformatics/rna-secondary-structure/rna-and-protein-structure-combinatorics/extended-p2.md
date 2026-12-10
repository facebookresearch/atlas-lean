# Second weight of the extended stack formula

With $(x)_r$ the falling factorial
(`Nat.descFactorial`), `extendedP2 k t` is

$$P_2(k,t) = \frac{k-t+1}{(k+1)_4\,(k+2t)_2}\bigl(7k^4 + (22t-22)k^3 +
(-3t^2-49t+17)k^2 \;-\; (22t^3+13t^2-37t+2)k + 6t^4 + 44t^3 - 4t^2 - 18t\bigr),$$

with Lean's convention that division by $0$ gives $0$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1.
