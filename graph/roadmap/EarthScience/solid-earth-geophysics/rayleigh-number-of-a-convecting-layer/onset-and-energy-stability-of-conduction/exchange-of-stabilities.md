# Reality of Rayleigh–Bénard mode exponents for nonnegative Rayleigh number

Consider a nonrotating Boussinesq fluid on $\mathbb R^2\times(0,1)$ with upward coordinate $z$, between two plates with fixed temperatures, the lower plate hotter. Linearize about the motionless state with a linear temperature profile, using the layer depth, the thermal diffusion time and the temperature difference between the plates as units. Write $R>0$ for the Rayleigh number and $P$ for the Prandtl number. For a normal mode whose vertical velocity and temperature disturbance are $W(z)$ and $\Theta(z)$ times $\exp\bigl(i(k_xx+k_yy)+s t\bigr)$, with real $k_x,k_y$, $k=\sqrt{k_x^2+k_y^2}$ and $s\in\mathbb C$, eliminating the pressure gives the boundary-value problem below. This derivation is not part of the formal statement, which is about the boundary-value problem. The boundary-value problem also makes sense for $R=0$, and the statement covers this case.

Let $k>0$, $P>0$, $R\ge 0$ and $s\in\mathbb C$. Let $W,\Theta:\mathbb R\to\mathbb C$ be such that $W$ is four times and $\Theta$ twice continuously differentiable on $[0,1]$, with all derivatives taken within $[0,1]$, so one-sided at $0$ and $1$, and such that $W$ and $\Theta$ are not both identically zero on $[0,1]$. Put $L=d^2/dz^2-k^2$ and suppose that on $[0,1]$

$$
\frac{s}{P}\,LW=L^2W-Rk^2\,\Theta,
\qquad
s\,\Theta=W+L\Theta .
$$

Suppose also that $W=\Theta=0$ at $z=0$ and at $z=1$, and that at each plate, independently of the other, $W'=0$ (a rigid plate, no slip) or $W''=0$ (a free plate, zero tangential stress). Primes denote $z$ derivatives.

Then $s$ is real. In particular a neutral mode, meaning $\operatorname{Re}s=0$, is stationary: $s=0$.

## Background

- [Boussinesq nondimensionalization and the Rayleigh number](../boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Sources

- D. N. Slinn, *Hydrodynamic Stability*, University of Florida, November 2004 PDFs: [Lecture 10](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-10.pdf), pp. 1–3 (base state); [Lecture 11](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-11.pdf), pp. 2–4 (scaling, mode equation and boundary data); [Lecture 12](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-12.pdf), pp. 1–3 (integral identity and reality of the exponent).
- A. Brandenburg, [*Handout 4: Rayleigh–Bénard problem (Part II)*](https://lcd-www.colorado.edu/~axbr9098/teach/ASTR_5410/lectures/4_Rayleigh_Benard_II/notes.pdf), University of Colorado, 31 August 2016, §1, p. 1, discussion between (3) and (4) (real exponents without rotation).
- I. G. Currie, [*The Instability of Fluids with Time Dependent Heating*](https://thesis.caltech.edu/9149/01/Currie_ig_1966.pdf), Caltech doctoral thesis, 1966, p. 3 (stationary onset for free, rigid and mixed boundaries).
- Lord Rayleigh, [*On Convection Currents in a Horizontal Layer of Fluid, when the Higher Temperature is on the Under Side*](https://archive.org/details/cu31924024536645/page/440/mode/2up), *Philosophical Magazine* 32 (1916), reprinted in *Scientific Papers*, vol. 6 (1920), art. 412, pp. 439–440, (34)–(39) (real roots for the free-slip sine modes).
