# Nuclear Spin Statistical Weights and the Ortho-Para Ratio

Under the symmetrization postulate for identical nuclei, each rovibronic level carries a nuclear spin statistical weight given by a character formula; for a homonuclear diatomic the two rotational parities have weights in ratio $(I+1)/I$, so the high-temperature ortho/para ratio of $\mathrm{H_2}$ is $3$.

Let $G$ be a finite molecular symmetry group whose elements act on the rovibronic space by a representation $\Gamma_{\mathrm{rve}}$ and on the nuclear spin space $V=\bigotimes_a \mathbb{C}^{2I_a+1}$ by permutation of the spin factors, with character $\chi_{\mathrm{ns}}$. For a permutation $P$ of identical nuclei, $\chi_{\mathrm{ns}}(P)=\prod_{c}(2I_c+1)$, the product running over the cycles $c$ of $P$, where $I_c$ is the common spin of the nuclei in $c$; the spatial inversion $E^*$ acts trivially on spins, so $\chi_{\mathrm{ns}}(PE^*)=\chi_{\mathrm{ns}}(P)$. Let $\Gamma_{\mathrm{tot}}$ be the one-dimensional character with $\Gamma_{\mathrm{tot}}(P)=-1$ if $P$ is an odd permutation of identical fermions and $+1$ otherwise (with $\Gamma_{\mathrm{tot}}(PE^*)=\pm\Gamma_{\mathrm{tot}}(P)$ according to the total parity label considered). For a rovibronic level carrying an irreducible representation $\Gamma$, the allowed complete states form the $\Gamma_{\mathrm{tot}}$-isotypic subspace of $\Gamma\otimes\Gamma_{\mathrm{ns}}$, whose dimension is

$$
g_{\mathrm{ns}}(\Gamma)=\frac{1}{|G|}\sum_{g\in G}\chi_{\Gamma}(g)\,\chi_{\mathrm{ns}}(g)\,\overline{\Gamma_{\mathrm{tot}}(g)} .
$$

For a homonuclear diatomic with nuclear spin $I\ge 0$ and $G=\{E,(12)\}$, $\chi_{\mathrm{ns}}(E)=(2I+1)^2$ and $\chi_{\mathrm{ns}}((12))=2I+1$, so the symmetric and antisymmetric spin subspaces have dimensions $(2I+1)(I+1)$ and $(2I+1)I$. Rovibronic levels symmetric under $(12)$ receive the first weight for bosons and the second for fermions, and conversely; for $I>0$ the weights are in ratio $(I+1)/I$, and for $I=0$ the levels antisymmetric under $(12)$ have weight $0$ (as for the even-$N$ levels of $^{16}\mathrm{O_2}$ in its $X\,{}^3\Sigma_g^-$ state). For $\mathrm{H_2}$ ($I=1/2$) in the ground vibronic state with levels $E_J=BJ(J+1)$, $B>0$, odd $J$ (ortho) have weight $3$ and even $J$ (para) weight $1$, and

$$
\lim_{T\to\infty}\frac{3\sum_{J\ \mathrm{odd}}(2J+1)e^{-BJ(J+1)/k_BT}}{\sum_{J\ \mathrm{even}}(2J+1)e^{-BJ(J+1)/k_BT}}=3 .
$$

## Context

Spin statistics explain the intensity alternation of rotational lines in homonuclear molecules and the existence of ortho and para hydrogen, one of the earliest confirmations of the Pauli principle for nuclei.

## Depends on

None.

## Proof depends on

None.

## Expansion

The weight formula is the multiplicity of a one-dimensional character in a tensor product, computed by orthogonality of characters. The cycle formula for $\chi_{\mathrm{ns}}$ follows by counting basis product states fixed by a permutation. The diatomic case is the decomposition of $V\otimes V$ into symmetric and antisymmetric parts. The high-temperature limit needs the lemma that the odd-$J$ and even-$J$ rotational sums are each asymptotic to $k_BT/(2B)$, proved by Euler-Maclaurin comparison with an integral. Prerequisites are the symmetrization postulate as a constraint on tensor-product states and character theory of finite groups.

## Sources

- H. C. Longuet-Higgins, The symmetry groups of non-rigid molecules, Mol. Phys. 6, 445-460 (1963), [doi:10.1080/00268976300100501](https://doi.org/10.1080/00268976300100501)
- L. D. Landau, E. M. Lifshitz, Quantum Mechanics: Non-Relativistic Theory, 3rd ed., Pergamon (1977), Sec. 86 and 105, [doi:10.1016/C2013-0-02793-4](https://doi.org/10.1016/C2013-0-02793-4)
