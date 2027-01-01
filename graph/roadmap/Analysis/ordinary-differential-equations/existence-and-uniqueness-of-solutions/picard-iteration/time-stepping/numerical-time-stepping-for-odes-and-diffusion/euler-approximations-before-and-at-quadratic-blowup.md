# A finite Euler iterate at the blowup time of a quadratic ODE

Let $Y_0 = 1$ and let each
$Y_{j+1}$ come from $Y_j$ by an explicit Euler step of size $1$ at the grid time $j$ for the field
$f(x, y) = y^2/3$, a θ-method step with $\theta = 0$; that is, $Y_{j+1} = Y_j + Y_j^2/3$. Then
$Y_2 = \frac{52}{27}$ and $Y_3 = \frac{6916}{2187}$. Moreover, some function $y$ with $y(0) = 1$
has the derivative $y(x)^2/3$ at every $x \in [0, 3)$; every such function has $y(2) = 3$ and
tends to $+\infty$ as $x$ increases to $3$; and no function $y$ with $y(0) = 1$ has the derivative
$y(x)^2/3$ at every $x \in [0, 3]$.

## Sources

- [J. Lebl, *Notes on Diffy Qs* (§1.7, pp. 57–59)](<https://www.jirka.org/diffyqs/diffyqs.pdf>), which computes $Y_2 = \frac{52}{27}$ and gives the value $y(2) = 3$ of the solution on p. 57, and notes on p. 59 that the solution tends to infinity at $3$ and has no value there; the exact value of $Y_3$, the solution's formula and uniqueness, and this form of the statement are derived here.
