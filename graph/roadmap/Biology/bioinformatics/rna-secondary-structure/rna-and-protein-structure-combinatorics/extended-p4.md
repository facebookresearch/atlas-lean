# Fourth weight of the extended stack formula

With $(x)_r$ the falling factorial
(`Nat.descFactorial`), `extendedP4 k t` is

$$P_4(k,t) = \frac{(t-1)(k+t+1)}{(k+1)_4\,(k+2t)_5}\,Q(k,t),$$

where

$$\begin{aligned} Q(k,t) = {} & 4k^6 + (16t-42)k^5 + (8t^2-106t+160)k^4 \;-\;
(24t^3-26t^2-204t+270)k^3 \\ & + (-10t^4+132t^3-244t^2-50t+196)k^2 \\ & +
(13t^5-8t^4-217t^3+468t^2-208t-48)k \;-\; 2t^6 - 20t^5 + 66t^4 + 68t^3 - 304t^2 + 192t,
\end{aligned}$$

with Lean's convention that division by $0$ gives $0$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1.
