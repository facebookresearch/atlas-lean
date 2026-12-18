# Holstein–Lang–Firsov Transformation and Small-Polaron Band Narrowing

The Lang–Firsov unitary transformation exactly removes the linear electron–phonon coupling of the Holstein model, lowering each site energy by $g^{2}\hbar\omega$ and dressing hopping with phonon displacement operators whose thermal average narrows the hopping to $t\,e^{-g^{2}\coth(\hbar\omega/2k_BT)}$.

Let $\Lambda$ be a finite lattice with a symmetric nearest-neighbor relation, spinless fermions $c_i$ with $n_i=c^{\dagger}_ic_i$, and bosons $b_i$, all fermion operators commuting with all boson operators. For $t\in\mathbb R$, $\hbar\omega>0$ and dimensionless coupling $g\in\mathbb R$, the Holstein Hamiltonian is

$$
H=-t\sum_{\langle i,j\rangle}c^{\dagger}_ic_j+\hbar\omega\sum_i b^{\dagger}_ib_i+g\hbar\omega\sum_i n_i\left(b_i+b^{\dagger}_i\right),
$$

the first sum running over ordered nearest-neighbor pairs. Let $S=g\sum_i n_i(b^{\dagger}_i-b_i)$, so $e^{S}$ is unitary, and let $X_i=\exp\!\big(g(b^{\dagger}_i-b_i)\big)$.

**Theorem.** (i) On the finite-boson-number vectors,

$$
e^{S}He^{-S}=-t\sum_{\langle i,j\rangle}c^{\dagger}_ic_j\,X_iX_j^{\dagger}+\hbar\omega\sum_ib^{\dagger}_ib_i-g^{2}\hbar\omega\sum_i n_i .
$$

(ii) Let $\langle\cdot\rangle_T$ be the Gibbs state of the free phonon Hamiltonian $\hbar\omega\sum_ib^{\dagger}_ib_i$ at temperature $T>0$. For $i\neq j$,

$$
\big\langle X_iX_j^{\dagger}\big\rangle_T=\exp\!\Big[-g^{2}\coth\!\Big(\frac{\hbar\omega}{2k_BT}\Big)\Big],
$$

which tends to $e^{-g^{2}}$ as $T\to0^{+}$. Hence the mean-field small-polaron hopping is $t_{\rm eff}=t\exp[-g^{2}\coth(\hbar\omega/2k_BT)]$, the leading approximation in the antiadiabatic strong-coupling regime $|t|\ll g^{2}\hbar\omega$.

## Context

The Lang–Firsov transformation is the standard route to small-polaron theory, explaining the exponential band narrowing and thermally activated hopping of charge carriers in molecular crystals, organic semiconductors and transition-metal oxides.

## Depends on

None.

## Proof depends on

None.

## Expansion

Using $[n_i,c_i]=-c_i$ and $[b_i,b^{\dagger}_i]=1$, one computes $e^{S}b_ie^{-S}=b_i-gn_i$ and $e^{S}c_ie^{-S}=c_iX_i^{\dagger}$, so $e^{S}c^{\dagger}_ic_je^{-S}=c^{\dagger}_ic_jX_iX_j^{\dagger}$. Substituting into the phonon and coupling terms gives $\hbar\omega b^{\dagger}_ib_i-g^{2}\hbar\omega n_i^{2}$, and $n_i^{2}=n_i$ for fermions. For (ii), independence of the oscillators at distinct sites factorizes the average, and the thermal expectation of a displacement operator $e^{\alpha b^{\dagger}-\bar\alpha b}$ in a Gibbs state is $\exp[-|\alpha|^{2}(\bar n+\tfrac12)]$ with $\bar n=(e^{\hbar\omega/k_BT}-1)^{-1}$, and $2\bar n+1=\coth(\hbar\omega/2k_BT)$. Prerequisites are the treatment of unbounded boson operators on a common invariant domain, the Baker–Campbell–Hausdorff identities for displacement operators, and the Gaussian thermal expectation formula.

## Sources

- T. Holstein, Studies of polaron motion: Part I. The molecular-crystal model, Ann. Phys. (N.Y.) 8 (1959) 325–342. [doi:10.1016/0003-4916(59)90002-8](https://doi.org/10.1016/0003-4916%2859%2990002-8)
