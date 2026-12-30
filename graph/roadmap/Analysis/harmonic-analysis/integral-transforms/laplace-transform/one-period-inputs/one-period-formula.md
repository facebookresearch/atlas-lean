# One period determines the Laplace transform of a periodic input

Let $P > 0$ and let
$f : \mathbb{R} \to \mathbb{R}$ be piecewise continuous on $[0, \infty)$, that is, continuous on
each interval $[0, T]$ outside finitely many points, with a finite limit from the right at every
$t \ge 0$ and a finite limit from the left at every $t > 0$, and suppose $f(t + P) = f(t)$ for
every $t \ge 0$. Then for every real $s > 0$ the Laplace integral of $f$ at $s$ converges
absolutely and

$$\int_0^\infty e^{-st} f(t)\,dt = \frac{\int_0^P e^{-st} f(t)\,dt}{1 - e^{-sP}}.$$

The values of $f$ at negative times play no role.

## Sources

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.2.6, pp. 305–306)](<https://www.jirka.org/diffyqs/diffyqs.pdf>), which derives the formula by splitting the integral at $P$ and notes that the transform of a piecewise continuous periodic input exists for $s > 0$, and [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.1.2, Theorem 6.1.2 and the remark extending it to piecewise continuous functions, pp. 296–297)](<https://www.jirka.org/diffyqs/diffyqs.pdf>) for that existence; the boundedness of a piecewise continuous periodic $f$ is derived here.
