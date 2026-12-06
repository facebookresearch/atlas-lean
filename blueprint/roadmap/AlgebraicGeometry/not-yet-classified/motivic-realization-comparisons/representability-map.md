# A normalized realization comparison system

Let $k$ be a field, let $\mathcal C$ be the category of Nisnevich sheaves of abelian groups on a small smooth site $\mathrm{Sm}/k$, and let $D(\mathcal C)$ be its unbounded derived category. Fix coefficient functors $C_q:\mathrm{Ab}\to\mathrm{Ch}(\mathcal C)$ for every $q\in\mathbb Z$, and a functorial K-injective resolution $\eta_C:C\to I(C)$ by quasi-isomorphisms.

For a pointed simplicial presheaf $X$, let $\widetilde{\mathbb Z}X$ be the degreewise reduced free abelian Nisnevich sheaf, and let $C_*(X)=N\widetilde{\mathbb Z}X$, placed in cochain degrees $-n$. Write

$$
K_I(p,q,V)=U\Gamma\bigl(\tau_{\leq0}(I(C_q(V))[p])\bigr).
$$

Here $U$ forgets the abelian group structure and uses its zero section as base point; $\Gamma$ is the inverse Dold–Kan functor after changing degree $-n$ to chain degree $n$; and $\tau_{\leq0}$ is good truncation, with degree-zero term the kernel of the outgoing differential. The reduced-free/Dold–Kan adjunction and truncation inclusion give a counit
$\epsilon:C_*(K_I(p,q,V))\to I(C_q(V))[p]$.

Let $Q_D$ denote passage to $D(\mathcal C)$ and $Q_H$ passage to the pointed Nisnevich $\mathbb A^1$-homotopy category $H_\bullet(k)$. A normalized comparison system consists of maps

$$
M_{X,p,q,V}:\operatorname{Hom}_{H_\bullet(k)}(Q_HX,Q_HK_I(p,q,V))
\longrightarrow
\operatorname{Hom}_{D(\mathcal C)}(Q_DC_*(X),Q_DC_q(V)[p])
$$

for every pointed simplicial presheaf $X$, every $p,q\in\mathbb Z$, and every abelian coefficient group $V$, satisfying, for every pointed simplicial presheaf map $a:X\to K_I(p,q,V)$,

$$
M_{X,p,q,V}(Q_Ha)
=(Q_D\eta_{C_q(V)})^{-1}[p]\circ Q_D\epsilon\circ Q_DC_*(a).
$$

The identification $Q_D(I(C)[p])\cong(Q_DI(C))[p]$ is understood in this formula. These maps and their stated normalization equation are the data of the system. Existence, naturality and bijectivity are additional assertions, with their own hypotheses.

## Sources

- The definition at revision 27b12d40e7e5a3d6a5b777d1a8a0c95d1e919bb9: [comparison-system data](https://github.com/facebookresearch/atlas-lean/blob/27b12d40e7e5a3d6a5b777d1a8a0c95d1e919bb9/MathlibExt/AlgebraicGeometry/MotivicRealizationComparisons.lean#L135), lines 123–148, including the fixed evaluation formula and its compatibility with the resolution augmentation.
