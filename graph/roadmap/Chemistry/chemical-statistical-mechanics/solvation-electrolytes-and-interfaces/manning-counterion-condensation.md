# Manning Counterion Condensation Threshold

For an infinite line charge with Manning parameter $\xi=l_B/b$ and $z$-valent counterions, the counterion Boltzmann weight is non-integrable at the line exactly when $z\xi\geq 1$, and the threshold neutralized fraction reducing the effective parameter to $z\xi_{\mathrm{eff}}=1$ is $1-1/(z\xi)$ when $z\xi>1$, with integrability holding strictly above this value.

Let a line charge of linear density $-e/b$ ($e>0$ the elementary charge, $b>0$ the charge spacing) lie along the axis of a cylindrical cell of radius $R>0$ filled with a solvent of dielectric constant $\varepsilon>0$ at temperature $T>0$ (Gaussian units). Let $l_B=e^2/(\varepsilon kT)$ be the Bjerrum length, $\xi=l_B/b$, and let counterions have charge $ze$ with integer $z\geq 1$. A single counterion at distance $r\in(0,R]$ from the axis has energy $U(r)=2z\xi kT\ln(r/R)$, so its configurational weight per unit length outside a core of radius $a\in(0,R)$ is

$$
Z(a)=\int_a^R 2\pi r\left(\frac{r}{R}\right)^{-2z\xi}dr.
$$

Then $Z(a)$ is finite for every $a\in(0,R)$, and $\lim_{a\to 0^+}Z(a)=+\infty$ if and only if $z\xi\geq 1$; for $z\xi<1$ the limit is $\pi R^2/(1-z\xi)$.

If a fraction $\theta\in[0,1]$ of the line charge is neutralized by bound counterions, the effective parameter is $\xi(1-\theta)$. The smallest $\theta\in[0,1]$ with $z\xi(1-\theta)\leq 1$ is

$$
\theta^{\ast}=\max\left(0,1-\frac{1}{z\xi}\right),
$$

so that $\xi_{\mathrm{eff}}=\xi(1-\theta^{\ast})=\min(\xi,1/z)$, and $\theta^{\ast}>0$ if and only if $\xi>1/z$.

## Context

Manning condensation explains why highly charged polyelectrolytes such as DNA behave as if their charge density were capped at a universal value set by the Bjerrum length. It underlies limiting laws for colligative and transport properties of polyelectrolyte solutions at vanishing salt.

## Depends on

None.

## Proof depends on

None.

## Expansion

The potential of a uniform line charge in two-dimensional electrostatics is logarithmic, giving the stated $U(r)$ and the power-law weight $r^{1-2z\xi}$ in the radial integral. The integral $\int_0 r^{1-2z\xi}dr$ converges iff $1-2z\xi>-1$, i.e. $z\xi<1$, with an explicit antiderivative giving the finite limit and a logarithmic divergence at the boundary case $z\xi=1$. The condensation fraction is the solution of a one-variable monotone inequality. The physical identification of $\theta^{\ast}$ with the condensed fraction in the limit of infinite dilution needs the cell-model Poisson-Boltzmann asymptotics, which is the missing analytic prerequisite beyond the elementary integrals.

## Sources

- G. S. Manning, Limiting laws and counterion condensation in polyelectrolyte solutions I. Colligative properties, J. Chem. Phys. 51 (1969) 924-933. [doi:10.1063/1.1672157](https://doi.org/10.1063/1.1672157)
