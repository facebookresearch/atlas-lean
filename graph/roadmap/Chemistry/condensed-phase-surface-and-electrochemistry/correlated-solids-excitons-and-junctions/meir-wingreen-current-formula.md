# Meir–Wingreen Current Formula for Interacting Junctions

For an interacting central region coupled by hopping to noninteracting leads, the steady current is exactly an energy integral of the interacting retarded, advanced and lesser Green's functions; with proportional lead couplings it involves only the interacting spectral function.

Let the central region have single-particle states $n=1,\dots,d$ (spin included) with arbitrary interactions, coupled to noninteracting leads $\alpha\in\{L,R\}$ with energies $\varepsilon_{k\alpha}$ by

$$
H_T=\sum_{k,\alpha,n}\left(V_{k\alpha,n}\,c^{\dagger}_{k\alpha}d_n+\overline{V_{k\alpha,n}}\,d^{\dagger}_nc_{k\alpha}\right).
$$

Let $\Gamma^{\alpha}_{mn}(E)=2\pi\sum_k\overline{V_{k\alpha,m}}V_{k\alpha,n}\,\delta(E-\varepsilon_{k\alpha})$, assumed to be a bounded positive semidefinite matrix function of $E$, and let $f_\alpha$ be the lead Fermi functions. Let $G^{r},G^{a},G^{<}$ be the Fourier-transformed retarded, advanced and lesser Green's functions of the central region in the nonequilibrium steady state, assumed to exist and to be independent of the initial state, and $A=i(G^{r}-G^{a})$. Let $I$ be the symmetrized steady charge current $(I_L-I_R)/2$ from $L$ to $R$, with $I_\alpha$ the current out of lead $\alpha$.

**Theorem.** (i)

$$
I=\frac{ie}{2h}\int_{-\infty}^{\infty}\mathrm{Tr}\Big\{\big[f_L\Gamma^{L}-f_R\Gamma^{R}\big]\big(G^{r}-G^{a}\big)+\big(\Gamma^{L}-\Gamma^{R}\big)G^{<}\Big\}\,dE .
$$

(ii) If $\Gamma^{L}(E)=\lambda\,\Gamma^{R}(E)$ for a constant $\lambda>0$ and all $E$, then

$$
I=\frac{e}{h}\int_{-\infty}^{\infty}\big[f_L(E)-f_R(E)\big]\,\frac{\lambda}{1+\lambda}\,\mathrm{Tr}\big\{\Gamma^{R}(E)A(E)\big\}\,dE ,
$$

which equals $\frac{e}{h}\int[f_L-f_R]\,\mathrm{Tr}\{\Gamma^{L}\Gamma^{R}(\Gamma^{L}+\Gamma^{R})^{-1}A\}\,dE$ whenever $\Gamma^{L}+\Gamma^{R}$ is invertible. (iii) For a noninteracting central region, (i) reduces to $I=\frac{e}{h}\int[f_L-f_R]\,\mathrm{Tr}[\Gamma^{L}G^{r}\Gamma^{R}G^{a}]\,dE$, the Landauer formula with the trace over spin-orbitals.

## Context

The Meir–Wingreen formula is the starting point for treating Coulomb blockade, Kondo resonances and vibronic effects in transport through molecules and quantum dots, since it expresses the exact current through local correlation functions of the interacting region.

## Depends on

- [Landauer–Büttiker Formula and Fisher–Lee Transmission Relation](landauer-buttiker-fisher-lee.md)

## Proof depends on

- [Landauer–Büttiker Formula and Fisher–Lee Transmission Relation](landauer-buttiker-fisher-lee.md)

## Expansion

The current out of lead $\alpha$ is $-e$ times the rate of change of its particle number, a mixed lead–dot lesser function, and the Langreth rules on the Keldysh contour express this mixed function through the dot Green's function and the free lead functions, giving $I_\alpha$ in terms of $G^{r},G^{a},G^{<}$ and $\Gamma^{\alpha}$; symmetrizing gives (i). In steady state $I_L=-I_R$, so any combination $xI_L-(1-x)I_R$ equals $I$; with proportional coupling choosing $x$ to cancel the $G^{<}$ term leaves only $G^{r}-G^{a}=-iA$, giving (ii). In the noninteracting case $G^{<}=iG^{r}(f_L\Gamma^{L}+f_R\Gamma^{R})G^{a}$ and $G^{r}-G^{a}=-iG^{r}(\Gamma^{L}+\Gamma^{R})G^{a}$, and substitution gives (iii). Prerequisites are the Keldysh contour formalism with Langreth rules, existence of the nonequilibrium steady state, and current conservation.

## Sources

- Y. Meir, N. S. Wingreen, Landauer formula for the current through an interacting electron region, Phys. Rev. Lett. 68 (1992) 2512–2515. [doi:10.1103/PhysRevLett.68.2512](https://doi.org/10.1103/PhysRevLett.68.2512)
