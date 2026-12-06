# Critical Rayleigh number between free-slip boundaries

For a Boussinesq fluid layer heated from below between two stress-free, isothermal boundaries, the conduction state has an exponentially growing normal mode exactly when the Rayleigh number exceeds $27\pi^4/4 \approx 657.5$; at onset the neutral cells have dimensionless horizontal wavenumber $\pi/\sqrt2$.

Let $\mathrm{Ra} > 0$ and $\mathrm{Pr} > 0$. In the dimensionless variables of [Boussinesq nondimensionalization and the Rayleigh number](boussinesq-nondimensionalization-and-the-rayleigh-number.md), the layer is $0 < z < 1$, with temperature measured from its value on the upper boundary, the conduction state is $u = 0$, $\theta = 1 - z$, and small disturbances $(u', p', \theta')$ of it satisfy the linearized equations

$$\frac{1}{\mathrm{Pr}}\frac{\partial u'}{\partial t} = -\nabla p' + \nabla^2u' + \mathrm{Ra}\,\theta' e_z, \qquad \nabla\cdot u' = 0, \qquad \frac{\partial\theta'}{\partial t} = u'_z + \nabla^2\theta',$$

on $\mathbb R^2\times(0, 1)\times\mathbb R$, with the free-slip, impermeable and fixed-temperature conditions

$$u'_z = \frac{\partial u'_x}{\partial z} = \frac{\partial u'_y}{\partial z} = \theta' = 0 \qquad \text{at } z = 0 \text{ and } z = 1 .$$

For an integer $n \ge 1$, a horizontal wavevector $(K_x, K_y)$ with $K = \sqrt{K_x^2 + K_y^2} > 0$, and $\Gamma \in \mathbb R$, put $X(x, y) = \cos(K_xx + K_yy)$ and $a^2 = n^2\pi^2 + K^2$. Then:

1. The linearized problem has a smooth solution with $u'_z = \sin(n\pi z)X(x, y)e^{\Gamma t}$ and $\theta' = \Theta\sin(n\pi z)X(x, y)e^{\Gamma t}$ for a constant $\Theta$ if and only if

    $$(\Gamma + a^2)\Big(\frac{\Gamma}{\mathrm{Pr}} + a^2\Big)a^2 = \mathrm{Ra}\,K^2 .$$

2. For fixed $n$ and $K$ this relation has a root $\Gamma > 0$ if and only if $\mathrm{Ra} > a^6/K^2$.

3. The minimum of $(n^2\pi^2 + K^2)^3/K^2$ over integers $n \ge 1$ and $K > 0$ is $27\pi^4/4$, attained only at $n = 1$, $K^2 = \pi^2/2$. Hence a normal mode of this form with real growth rate $\Gamma > 0$ exists for some $n$ and $(K_x, K_y)$ if and only if $\mathrm{Ra} > 27\pi^4/4$.

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Proof depends on

- [Boussinesq nondimensionalization and the Rayleigh number](boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Expansion

In the mode, the temperature equation gives $\Theta = 1/(\Gamma + a^2)$, and $\Gamma + a^2 \neq 0$ since otherwise it would force $u'_z = 0$. Incompressibility and the horizontal momentum equations are satisfied by $u'_h = (n\pi/K^2)\cos(n\pi z)\nabla_hX\,e^{\Gamma t}$ with $p' = -(\Gamma/\mathrm{Pr} + a^2)(n\pi/K^2)\cos(n\pi z)X e^{\Gamma t}$, and the vertical momentum equation then reduces to the relation of item 1. Equivalently, taking the curl twice eliminates the pressure and gives a single equation for $u'_z$ coupled to $\theta'$. The left side of the relation is strictly increasing for $\Gamma \ge 0$ and equals $a^6$ at $\Gamma = 0$, which gives item 2. Writing $s = K^2$, the derivative of $(\pi^2 + s)^3/s$ vanishes only at $s = \pi^2/2$, which gives item 3. Multiplication by $\mathrm{Pr}/a^2$ gives a monic quadratic in $\Gamma$. Its discriminant is $a^4(1-\mathrm{Pr})^2+4\mathrm{Pr}\,\mathrm{Ra}\,K^2/a^2>0$, so both roots for this family of modes are real. Rigid no-slip boundaries replace $\partial^2u'_z/\partial z^2 = 0$ by $\partial u'_z/\partial z = 0$; the modes are no longer pure sines.

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 5.3, "Rayleigh-Bénard Convection", Section 5.3.1, "The Boussinesq Approximation", and Section 5.3.2, "Perturbation Analysis", stress-free conditions (5.30), mode equations (5.31)–(5.38), dispersion relation (5.39), threshold (5.40) and the minimization that follows it, pp. 196–205; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
