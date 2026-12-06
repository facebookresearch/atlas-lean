# Monotone conservative three-point schemes and the Crandall–Tartar L¹ contraction

Every conservative three-point finite-volume scheme whose update map is coordinatewise nondecreasing is order-preserving, $L^\infty$-stable, total-variation-diminishing, and an $L^1$ contraction by the Crandall–Tartar lemma.

Consider an explicit three-point conservative finite-volume operator $(\mathcal{H} U)_j = H(U_{j-1}, U_j, U_{j+1}) = U_j - \lambda (F(U_j, U_{j+1}) - F(U_{j-1}, U_j))$ with locally Lipschitz consistent numerical flux $F$. The scheme is monotone on an interval $[a, b]$ if $H$ is a nondecreasing function of each of its three arguments on $[a, b]^3$. If $\mathcal{H}$ is conservative and monotone on $[a, b]$, then for all $U, V : \mathbb{Z} \to [a, b]$:

1. (**Order preservation and $L^\infty$ bounds**) $U \le V$ implies $\mathcal{H} U \le \mathcal{H} V$, and $\inf_k U_k \le (\mathcal{H} U)_j \le \sup_k U_k$ for all $j$;
2. (**$L^1$ contraction**) if $U - V \in \ell^1(\mathbb{Z})$, then

$$
\|\mathcal{H} U - \mathcal{H} V\|_{\ell^1} \le \|U - V\|_{\ell^1};
$$

3. (**TVD property**) if $U$ has finite total variation $\mathrm{TV}(U) = \sum_{j \in \mathbb{Z}} |U_{j+1} - U_j| < \infty$, then $\mathrm{TV}(\mathcal{H} U) \le \mathrm{TV}(U)$.

By the Crandall–Tartar lemma, any mapping $\mathcal{H}$ preserving sums of differences $\sum_j (U_j - V_j)$ on an $\ell^1$ coset is order-preserving if and only if it is an $\ell^1$ contraction; applying $\ell^1$ contraction to $U$ and its spatial shift $(S U)_j = U_{j+1}$ immediately yields the TVD bound.

## Depends on

- [Conservative three-point finite-volume scheme and discrete mass conservation](conservative-three-point-finite-volume-scheme.md)
- [Discrete total variation and total-variation-diminishing (TVD) schemes](discrete-total-variation-and-tvd-schemes.md)

## Proof depends on

- [Conservative three-point finite-volume scheme and discrete mass conservation](conservative-three-point-finite-volume-scheme.md)

## Sources

- [M. G. Crandall and A. Majda, Monotone difference approximations for scalar conservation laws, *Math. Comp.* 34 (1980), 1–21](https://doi.org/10.1090/S0025-5718-1980-0551288-3), Section 3, Proposition 3.1 and Lemma 3.2, pp. 5–7.
- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002](https://doi.org/10.1017/CBO9780511791253), Section 12.12, pp. 245–246.
