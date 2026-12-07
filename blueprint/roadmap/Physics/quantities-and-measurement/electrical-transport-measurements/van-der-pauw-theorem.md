# Van der Pauw theorem

For a thin, homogeneous, simply connected conducting sheet with four point contacts on its edge, the two four-probe resistances satisfy $e^{-\pi R_A/R_s} + e^{-\pi R_B/R_s} = 1$, where $R_s$ is the sheet resistance, whatever the sheet's shape.

Let $\Omega \subset \mathbb R^2$ be a bounded simply connected domain with piecewise smooth boundary, occupied by a homogeneous isotropic conductor of resistivity $\rho > 0$ and uniform thickness $d > 0$, with sheet resistance $R_s = \rho/d$. Let $A, B, C, D$ be four distinct points of $\partial\Omega$ in this cyclic order, used as point contacts. The steady potential $u$ for a current $I$ entering at one contact and leaving at another is the solution, unique up to a constant, of $\Delta u = 0$ in $\Omega$ with zero normal current on $\partial\Omega$ away from the two contacts and point sources of strength $\pm I R_s$ there. Define $R_A = (u(D) - u(C))/I$ for current entering at $A$ and leaving at $B$, and $R_B = (u(A) - u(D))/I$ for current entering at $B$ and leaving at $C$.

**Theorem.** Under these hypotheses $R_A, R_B > 0$ and

$$
\exp\!\Big(-\frac{\pi R_A}{R_s}\Big) + \exp\!\Big(-\frac{\pi R_B}{R_s}\Big) = 1.
$$

The hypotheses matter: the relation fails for a sheet with a hole, for anisotropic or inhomogeneous material, and for contacts of finite size away from the point-contact limit. Given $R_A$ and $R_B$, the equation has a [unique positive solution](unique-sheet-resistance-from-van-der-pauw.md), which is how $R_s$ is measured.

## Depends on

None.

## Proof depends on

None.

## Expansion

The classical proof has two steps, each a page of its own:

1. **The half-plane case.** For the upper half-plane with contacts at real points $a < b < c < d$, the potential of a boundary point source of current $I$ is $-\frac{IR_s}{\pi}\ln|z - a| + \text{const}$, which gives
$R_A = \frac{R_s}{\pi}\ln\frac{(c - a)(d - b)}{(c - b)(d - a)}$ and $R_B = \frac{R_s}{\pi}\ln\frac{(c - a)(d - b)}{(b - a)(d - c)}$.
The relation then reduces to the polynomial identity $(c - b)(d - a) + (b - a)(d - c) = (c - a)(d - b)$.
2. **Conformal invariance.** By the Riemann mapping theorem and boundary correspondence for domains with piecewise smooth boundary, a conformal bijection maps $\Omega$ onto the half-plane carrying the contacts to real points in the same cyclic order; the Neumann problem with point sources, and hence each four-probe resistance, is invariant under conformal maps in two dimensions.

Further prerequisites: existence and uniqueness of the Neumann problem with boundary point sources, the definition of four-probe resistance as a potential difference, and positivity of $R_A$ and $R_B$ from the maximum principle.

## Sources

- University of California, Berkeley, Physics 111B Advanced Experimentation Laboratory, *Van Der Pauw Theorem* (Hall Effect in Semiconductor), [lab page](https://experimentationlab.berkeley.edu/appendices/SHE-Van-Der-Pauw-Theorem/).
- K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, *Determination of topological properties of thin samples by the van der Pauw method*, arXiv preprint (2019), [arXiv:1905.09775v1](https://arxiv.org/abs/1905.09775v1), Eq. (2) and its statement for simply connected domains.
- L. J. van der Pauw, *A method of measuring specific resistivity and Hall effect of discs of arbitrary shape*, Philips Research Reports 13, 1–9 (1958).
