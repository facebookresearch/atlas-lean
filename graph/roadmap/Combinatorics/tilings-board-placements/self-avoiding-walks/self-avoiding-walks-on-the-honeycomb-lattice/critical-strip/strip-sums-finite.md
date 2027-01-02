# Summability of the critical honeycomb strip series

For every integer $N\ge1$ and every $k\in\mathbb Z$, the series of walk
weights defining the endpoint masses $K_N(k)$ and $L_N(k)$ are summable.
The series of $K_N(k)$ and of $L_N(k)$ over $\mathbb Z$ are summable, and
the series of $kK_N(k)$ over positive integers $k$ is summable. The last
series weights an arch by its horizontal displacement, not its walk length.

## Depends on

- [Strip arch kernel](arch-kernel.md)
- [Strip bridge kernel](bridge-kernel.md)
- [Rightward arch-displacement moment](displacement-moment.md)

## Proof depends on

- [Boundary identity in a parallelogram](../../observable/boundary-identity.md)
- [Critical bridge mass is at most one](../../bridge-bounds/bridge-bound.md)

## Proof

Finitely many arches of the strip lie in one parallelogram of the boundary
identity. All its terms are nonnegative, so the weights of these arches add up
to at most $1/\cos(3\pi/8)$. The weights of the bridges add up to at most $1$.
Grouping the walks by their last vertex gives the series for $K_N(k)$ and
$L_N(k)$ and their series over $k$.

For the last series, let $\gamma$ run over all arches of the strip and let
$\ell(\gamma)$ be the number of listed vertices. By Corollary 8 of Beaton et
al. at $y=1$, the series $\sum_\gamma x^{\ell(\gamma)}$ converges for some
$x>\rho=(2+\sqrt2)^{-1/2}$. So $\sum_\gamma\ell(\gamma)\rho^{\ell(\gamma)}$
converges. An arch from $U_{0,0}$ to $U_{k,0}$ with $k\ge1$ lists at least
$2k+1$ vertices, so $\sum_{k\ge1}kK_N(k)$ is at most that sum.

## Related statements

- [Critical honeycomb strip mass and horizontal displacement moment](../critical-honeycomb-strip-mass-and-displacement.md)

## Sources

- A. Glazman and I. Manolescu, *Self-avoiding walk on $\mathbb Z^2$ with Yang–Baxter weights: universality of critical fugacity and 2-point function*, Ann. Inst. Henri Poincaré Probab. Stat. 56 (2020), 2281–2300, https://doi.org/10.1214/19-AIHP1024, Corollary 2.3 and its proof with every angle $\pi/3$ and $T=N$ (the first two bounds), numbered as in arXiv:1708.00395v3.
- N. R. Beaton, M. Bousquet-Mélou, J. de Gier, H. Duminil-Copin and A. J. Guttmann, *The critical fugacity for surface adsorption of self-avoiding walks on the honeycomb lattice is $1+\sqrt2$*, Comm. Math. Phys. 326 (2014), 727–754, https://doi.org/10.1007/s00220-014-1896-1, Corollary 8 and its proof at $y=1$ for the strip of height $T=N$, numbered as in arXiv:1109.0358v5. The bound for the last series is derived here from it.
- OpenAI math repository.
