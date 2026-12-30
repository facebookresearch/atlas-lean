# Matrix-free action of the reduced interface tangent

Fix one outer iteration, its moved fluid region $\Omega$, the interface $\Sigma$ and the rest $\Gamma_F$ of the fluid boundary. Let $n$ point out of the fluid, $\rho_F>0$ be the constant fluid density and $\delta t>0$ the time step. Retain the structure tangent $DK$ from this iteration.

Use the following discrete conventions to make the input and output spaces explicit. Let $D$ be the real interface displacement space on the reference interface $\hat\Sigma$, with fixed coordinates in $\mathbb R^m$. Let $X$ be the full discrete structure displacement space and $T:X\to D$ its linear interface trace. Fix the interface bijection $A:\hat\Sigma\to\Sigma$ of this mesh move. Represent a reference displacement $z\in D$ on the moved interface by $z_\Sigma=z\circ A^{-1}$, using the discrete field represented by its coordinates.

For one GMRES solve, require fixed linear pressure and structure solution maps on the data used, with fixed transport, load assembly and trace. In particular, require the following action to be a single linear map $\widetilde R':D\to D$ throughout that solve. These are inputs to the definition, not assertions about arbitrary discretizations.

1. Compute the pressure increment $\delta p$ on this geometry:

    $$
    \Delta\delta p=0\quad\text{in }\Omega,\qquad
    \partial_n\delta p=-\frac{\rho_F}{(\delta t)^2}z_\Sigma\cdot n\quad\text{on }\Sigma,\qquad
    \delta p=0\quad\text{on }\Gamma_F.
    $$

2. Use the pressure load $\delta f$ on the structure. For a test displacement $\hat\varphi\in X$, put $\varphi=(T\hat\varphi)\circ A^{-1}$ on $\Sigma$. With $d\sigma$ the surface measure, the action is

    $$
    \langle\delta f,\hat\varphi\rangle=\int_\Sigma\delta p\,n\cdot\varphi\,d\sigma.
    $$

3. Solve $DK\,\delta d=\delta f$ for the full structure increment $\delta d\in X$. Take its reference interface trace $\delta z=T\delta d\in D$.
4. Return $\widetilde R'z=z-\delta z$ in the original reference coordinates.

The pressure problem here is for an increment. Its zero data on $\Gamma_F$ are not the prescribed traction data of the full fluid solve.

## Depends on

- [Interface residual for implicit fluid–structure coupling](interface-residual.md), for the sign of the residual being linearized.
- [Fixed-domain pressure model for fluid–structure coupling](reduced-pressure-model.md), for the reduced model and the normal derivative.
- [Positive-definite real or complex inner product](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md), for the dot products.
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), with real values and the given surface measure.
- [Linear map](../../../../../../Algebra/modules/linear-map.md), for the structure tangent and the load functional.
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md), for the discrete displacement spaces.
- The mesh map on the interface, the discrete structure trace and the transport of the trace to the moved interface.
- The pressure-increment and structure-tangent solvers on the chosen discretization.

## Proof depends on

None; this is a definition.

## Expansion

Specify the discrete trace and the interface map used to transport both the trial increment and the test trace. Give the pressure solve, load assembly and structure solve on their discrete spaces, including how a pressure representative is chosen if needed. Check that these choices give one fixed linear response in the reference interface coordinates during each inner solve.

## Sources

- Jean-Frédéric Gerbeau and Marina Vidrascu, [*A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in blood flows*](https://www.numdam.org/item/10.1051/m2an:2003049.pdf), *ESAIM: Mathematical Modelling and Numerical Analysis* **37** (4), 2003, 631–647, §§2.1–2.2, pp. 632–634, especially (7)–(8), §3.1, p. 635, (15), and §4.4, pp. 639–640, steps 2.2, 2.4 and 3.1(i)–(iv), for the pressure, load and tangent operations. The explicit maps $A,T$ and fixed linear solution maps are conventions here for interpreting the product on one discrete space.
