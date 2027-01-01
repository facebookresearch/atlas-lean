# Detecting imperfect contacts in a layered conducting disk

In a disk of known radius $R$, suppose there are finitely many concentric regions with positive constant isotropic conductivities. At each interior interface $r=b$ impose the following **model hypothesis**, with the derivative taken in the increasing-radius direction on both sides:

$$ j=\sigma_{\rm in}\partial_r u_{\rm in}=\sigma_{\rm out}\partial_r u_{\rm out},\qquad u_{\rm out}-u_{\rm in}=\beta j,\qquad 0\le\beta<\infty.$$

Thus $\beta$ is a contact resistance for flux **per unit length**, not for total current around the circle. In each region $\operatorname{div}(\sigma\nabla u)=0$; the core solution is regular at zero. At the outside prescribe $u(R,\theta)=\cos(n\theta)$, with no additional outer resistance. For each measured positive integer $n$ record the outward flux coefficient $\lambda_n$ multiplying the same cosine. Use the normalized reading $Y_R(n)=R\lambda_n/n$. The conductivities, resistances, interior radii and number of regions are unknown.

On **any unbounded set of labeled angular indices**, exact readings recover the whole reduced disk. A fictitious interface (the same material with zero resistance) is removed; a positive resistance between identical materials is *not* fictitious. The distinction comes from the reciprocal admittance, which separates a term linear in $n$ from the material response.

More precisely, compare two different reduced disks with the same outer material. Let $b$ be the outermost radius at which they first differ when read inwards: the contact type or value differs, or the material immediately inside differs. At a radius absent in one disk use zero resistance and continued material for that disk. Let $q$ be the number of **common positive** contacts strictly outside $b$. There is a nonzero real constant $C$ such that, as $n\to\infty$,

$$Y_R^{(1)}(n)-Y_R^{(2)}(n)=C(b/R)^{2n}n^{-2q-s}(1+o(1)).$$

The local exponent $s$ is zero for a perfect contact versus a positive one, or for different materials behind two perfect contacts; it is one for unequal strictly positive resistances, and two for different materials behind the same strictly positive resistance. Thus the $2n$th root of the absolute difference gives the depth ratio even when common resistive contacts suppress it by additional powers of $n$. Different outer materials instead have a nonzero limiting difference. These are exact asymptotics for comparison of two fixed disks, not uniform noise bounds.

## Depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](../../../../partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/conductivity-equation-dirichlet-problem.md): the conductivity equation $\operatorname{div}(\sigma\nabla u)=0$, imposed here in each region separately.
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the gradient $\nabla u$.
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): the radial flux $\sigma\partial_r u$ at each interface and at $r=R$.
- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](../../../../partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/dirichlet-to-neumann-map.md): the reading $\lambda_n$ is the voltage-to-flux response on the mode $\cos(n\theta)$, here for the transmission problem above.

## Proof depends on

- [Regular Sturm–Liouville equation](regular-equation.md): the separated equation inside each homogeneous shell.
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): the energy identity with interface contributions.

## Expansion

- The energy identity with the two one-sided traces at a resistive contact.
- The transfer of a radial mode through a homogeneous shell.
- Removal of an interface using the large-mode limit of the reciprocal admittance.
- The forward check of an inverse reconstruction on all supplied modes.
- Propagation of the first mismatch through common shells and contacts.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=236), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.1), (6.4.3)–(6.4.10), printed pp. 226–227, and the annulus remark on printed p. 228, for polar separation, the two radial powers and the regular core. The resistive transmission law is a model hypothesis. The main result is derived here.
