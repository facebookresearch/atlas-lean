# Reality of Rayleigh–Bénard mode exponents

Consider a nonrotating Boussinesq fluid on $\mathbb R^2\times(0,1)$ with upward coordinate $z$. The two plates have fixed temperatures, hotter at the bottom. Linearize about the motionless state with a linear temperature profile. Write $R>0$ for the Rayleigh number and $P>0$ for the Prandtl number, using the layer depth and thermal diffusion time as units.

Take a normal mode whose vertical velocity is

$$
W(z)\exp\bigl(i(k_xx+k_yy)+s t\bigr),
\qquad k=\sqrt{k_x^2+k_y^2}>0,
$$

where $(x,y)$ are horizontal coordinates, $t$ is time, $k_x,k_y$ are real, $i^2=-1$ and $s\in\mathbb C$. Specifically, let $W\in C^6([0,1];\mathbb C)$ be nonzero and put $L=d^2/dz^2-k^2$. Require

$$
(L-s)(L-s/P)LW=-Rk^2W\qquad (0<z<1).
$$

At each endpoint impose impermeability and fixed temperature in the form

$$
W=0,\qquad (L-s/P)LW=0.
$$

Choose the remaining condition separately at each plate: $W'=0$ for a rigid plate (no slip), or $W''=0$ for a free plate (zero tangential stress). Primes denote $z$ derivatives.

Then $s$ is real. In particular a neutral mode, meaning $\operatorname{Re}s=0$, is stationary: $s=0$.

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Proof depends on

- [Integration by parts on an interval](../../../../Analysis/real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md)

## Sources

- D. N. Slinn, *Hydrodynamic Stability*, University of Florida, November 2004 PDFs: [Lecture 10](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-10.pdf), pp. 1–3 (base state); [Lecture 11](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-11.pdf), pp. 2–4 (scaling, mode equation and boundary data); [Lecture 12](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-12.pdf), pp. 1–3 (integral identity and reality of the exponent).
- A. Brandenburg, [*Handout 4: Rayleigh–Bénard problem (Part II)*](https://lcd-www.colorado.edu/~axbr9098/teach/ASTR_5410/lectures/4_Rayleigh_Benard_II/notes.pdf), University of Colorado, 31 August 2016, §1, p. 1, discussion between (3) and (4) (real exponents without rotation).
- I. G. Currie, [*The Instability of Fluids with Time Dependent Heating*](https://thesis.caltech.edu/9149/01/Currie_ig_1966.pdf), Caltech doctoral thesis, 1966, p. 3 (stationary onset for free, rigid and mixed boundaries).
- Lord Rayleigh, [*On Convection Currents in a Horizontal Layer of Fluid, when the Higher Temperature is on the Under Side*](https://archive.org/details/cu31924024536645/page/440/mode/2up), *Philosophical Magazine* 32 (1916), reprinted in *Scientific Papers*, vol. 6 (1920), art. 412, pp. 439–440, (34)–(39) (real roots for the free-slip sine modes).
