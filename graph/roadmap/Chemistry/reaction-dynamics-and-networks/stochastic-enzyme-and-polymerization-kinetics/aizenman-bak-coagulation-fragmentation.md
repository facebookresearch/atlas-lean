# Aizenman–Bak Coagulation–Fragmentation Convergence Theorem

For the continuous coagulation–fragmentation equation with constant rates obeying detailed balance, solutions with finite mass and entropy exist, are unique, conserve mass, and converge to the exponential equilibrium of the same mass, the relative entropy serving as a Lyapunov function.

Equation. Let $k_c > 0$ and $k_f > 0$ be the constant coagulation and fragmentation rates. For a size density $c(t,x) \ge 0$, $x \in (0,\infty)$, consider

$$
\partial_t c(t,x) = \frac{k_c}{2}\int_0^x c(t,y)\,c(t,x-y)\,dy - k_c\, c(t,x) \int_0^\infty c(t,y)\,dy - \frac{k_f}{2}\, x\, c(t,x) + k_f \int_x^\infty c(t,y)\,dy,
$$

in which any two clusters merge at rate $k_c$ and a cluster of size $x$ splits into an unordered pair of sizes $y$ and $x - y$ at rate $k_f$ per unit $dy$, so that it breaks at total rate $k_f x/2$. For $\rho > 0$ the detailed-balance equilibria $k_c\, c(x)c(y) = k_f\, c(x+y)$ of mass $\int_0^\infty x\, c(x)\,dx = \rho$ reduce to the single function

$$
c_\rho(x) = \frac{k_f}{k_c}\, e^{-\lambda_\rho x}, \qquad \lambda_\rho = \sqrt{\frac{k_f}{k_c\, \rho}} .
$$

Theorem. Let $c_0 \ge 0$ be measurable with $\int_0^\infty (1 + x)\, c_0(x)\, dx < \infty$, $\rho = \int_0^\infty x\, c_0(x)\, dx > 0$, and $\int_0^\infty c_0 \lvert \log c_0 \rvert\, dx < \infty$. Then there is a unique global solution $c \in C([0,\infty); L^1((0,\infty),(1+x)dx))$ with $c(0) = c_0$, it stays nonnegative, it conserves mass, $\int_0^\infty x\, c(t,x)\,dx = \rho$ for all $t \ge 0$, and the relative entropy

$$
H(c \mid c_\rho) = \int_0^\infty \Bigl(c \log\frac{c}{c_\rho} - c + c_\rho\Bigr)\, dx
$$

is finite and nonincreasing along the solution. Moreover $c(t,\cdot) \to c_\rho$ in $L^1(0,\infty)$ as $t \to \infty$, and the total number of clusters $N(t) = \int_0^\infty c(t,x)\,dx$ solves $\dot N = (k_f\rho - k_c N^2)/2$, so $N(t) \to \sqrt{k_f \rho/k_c} = \int_0^\infty c_\rho$.

## Context

This is the prototype H-theorem for reversible aggregation, showing how detailed balance forces a polymerizing system to relax to a unique size distribution selected only by its conserved mass.

## Depends on

None.

## Proof depends on

None.

## Expansion

Existence and uniqueness come from a fixed-point argument in the weighted $L^1$ space, using that the constant-kernel coagulation operator is locally Lipschitz there and that the fragmentation operator is linear and dissipative; nonnegativity and mass conservation follow from the weak form tested against $1$ and $x$. The closed equation for $N$ comes from testing against $1$: coagulation removes clusters at rate $k_c N^2/2$ and fragmentation creates them at rate $(k_f/2)\int x c = k_f\rho/2$. The entropy dissipation is $D(c) = \frac12 \iint (k_c c(x)c(y) - k_f c(x+y))(\log(k_c c(x)c(y)) - \log(k_f c(x+y)))\,dx\,dy \ge 0$, and $\frac{d}{dt}H(c \mid c_\rho) = -D(c)$ because $\log c_\rho(x) = \log(k_f/k_c) - \lambda_\rho x$, so the constant part combines with the rate constants inside the logarithms of $D$ and the part linear in $x$ is constant by mass conservation. Convergence follows from compactness of the trajectory in weak $L^1$ (from the entropy bound and the conserved mass), identification of all limit points as zeros of $D$ with mass $\rho$, and upgrading to strong convergence via the Csiszár–Kullback inequality and continuity of the entropy along the flow.

## Sources

- M. Aizenman and T. A. Bak, Convergence to equilibrium in a system of reacting polymers, Comm. Math. Phys. 65 (1979) 203–230. [doi:10.1007/bf01197880](https://doi.org/10.1007/bf01197880)
