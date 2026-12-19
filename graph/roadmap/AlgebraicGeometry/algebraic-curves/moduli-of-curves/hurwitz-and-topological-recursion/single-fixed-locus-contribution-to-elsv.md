# Single fixed-locus contribution to the ELSV Hurwitz integral

**Lemma (Graber–Vakil, Proposition 4.7).** Work over $\mathbb C$. Let $g\ge 0$, let $\mu=(\mu_1,\ldots,\mu_n)$ be a partition of $d>0$, and suppose $2g-2+n>0$. Put $k=d-n$ and $r=2g-2+d+n$. Let $L_\infty$ be the locus of branch divisors of degree $k+r$ containing $k[\infty]$. Write $M$ for its stack-theoretic inverse image under the branch morphism on $\overline{\mathcal M}_g(\mathbb P^1,d)$ and $\mathrm{br}:M\to L_\infty$ for the restriction. Let $M_\mu$ be the reduced union of components whose general maps have irreducible source and smooth points over $\infty$ with multiplicities given by $\mu$, and write $m_\mu$ for their branch-divisor multiplicity.

Use the standard torus action on $\mathbb P^1$ with tangent weight $1$ at $0$. Put $p=k[\infty]+r[0]$, and let $[p]$ be its equivariant point class in $L_\infty$. Let $F_0$ be the fixed locus with one genus-$g$ contracted subcurve over $0$ and $n$ rational tails mapping with degrees $\mu_i$, each totally ramified over $0$ and $\infty$. Let $C_0$ be the summand on $F_0$ in the localization of $[M]^{\mathrm{vir}}$, where $[M]^{\mathrm{vir}}$ is the refined pullback of the ambient stable-map virtual class along the inclusion of $L_\infty$ into the symmetric power. Then

$$m_\mu\int_{M_\mu}\mathrm{br}^{*}[p]=\int_{F_0}\mathrm{br}^{*}[p]\cap C_0.$$

The proof localizes the virtual cycle component by component. Fixed loci with excess ramification at $\infty$ map to a different branch divisor, where the point class restricts to zero. Among fixed loci with exactly $k$ ramification at $\infty$, a component meeting $F_0$ cannot meet another such fixed locus. If that component is not in $M_\mu$, its general map has a contracted component away from $\infty$, so its branch image misses a general residual divisor of $r$ distinct points. Its integral is therefore zero. This identifies the contribution from $m_\mu[M_\mu]$ with the integral of the full localization summand $C_0$; it does not assert that all other summands of $[M]^{\mathrm{vir}}$ vanish as classes.

## Depends on

- [Branch-divisor multiplicity for a prescribed Hurwitz profile](branch-divisor-multiplicity-for-a-hurwitz-profile.md)

## Sources

- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, Compositio Math. 135 (2003), §§3.7–3.8, pp. 29–30; §§4.1–4.6 and Proposition 4.7 with proof, pp. 31–34, [https://doi.org/10.1023/a:1021791611677](https://doi.org/10.1023/a:1021791611677).
