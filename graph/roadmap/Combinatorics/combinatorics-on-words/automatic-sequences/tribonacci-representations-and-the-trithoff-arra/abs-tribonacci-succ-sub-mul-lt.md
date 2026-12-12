# Tribonacci approximation error bound

Let $T_0 = T_1 = 0$, $T_2 = 1$,
$T_{m+3} = T_{m+2} + T_{m+1} + T_m$ be the Tribonacci numbers, let $\alpha$ be the real root of
$x^3 = x^2 + x + 1$, and let $\beta$ be a non-real complex root of the same equation, with
$\gamma = \overline{\beta}$ the other non-real root. Then for every natural number $n$,

$$|T_{n+1} - \alpha T_n| < \frac{2 \alpha^{-n/2}}{|\beta - \gamma|}.$$

## Sources

- Eric Chen, Adam Ge, Andrew Kalashnikov, Ella Kim, Evin Liang, Mira Lubashev, Matthew Qian, Rohith Raghavan, Benjamin Taycher, Samuel Wang and Tanya Khovanova, *Generalizing the Wythoff Array and Other Fibonacci Facts to Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4, [Lemma 2, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf#page=8). The authors choose the root with positive imaginary part and state the strict estimate; their triangle-inequality calculation gives the weak bound. Strictness for either conjugate is proved here.
