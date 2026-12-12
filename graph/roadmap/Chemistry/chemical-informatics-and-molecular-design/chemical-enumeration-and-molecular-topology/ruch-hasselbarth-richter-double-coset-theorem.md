# Ruch–Hässelbarth–Richter double coset theorem for isomer enumeration

Isomers obtained by placing ligands on the sites of a molecular skeleton correspond bijectively to double cosets $G\backslash S_n/S_\lambda$ of the skeleton's symmetry group and the Young subgroup of the ligand multiplicities; their number is a cycle-index coefficient.

A *skeleton* with $n\ge1$ sites is the set $X=\{1,\dots,n\}$ together with a subgroup $G\le S_n$, the permutations of sites induced by the symmetry operations allowed to identify molecules (the proper rotations, or all point-group operations when mirror images are identified). Let $\lambda=(\lambda_1,\dots,\lambda_m)$ be a composition of $n$ into positive parts, $L=\{\ell_1,\dots,\ell_m\}$ a set of ligand types, and $\Omega_\lambda$ the set of maps $f:X\to L$ with $\lvert f^{-1}(\ell_j)\rvert=\lambda_j$. Two maps give the same *isomer* if they differ by an element of $G$, that is $f'=f\circ g^{-1}$ for some $g\in G$. Fix $f_0\in\Omega_\lambda$ and let $S_\lambda=\{\sigma\in S_n:f_0\circ\sigma=f_0\}\cong S_{\lambda_1}\times\dots\times S_{\lambda_m}$ be the Young subgroup.

**Theorem.**

1. The map $\pi\mapsto f_0\circ\pi^{-1}$ induces a bijection $S_n/S_\lambda\to\Omega_\lambda$ that is $S_n$-equivariant, and hence a bijection between the set of isomers $G\backslash\Omega_\lambda$ and the set of double cosets $G\backslash S_n/S_\lambda$.
2. The isomer of $f_0\circ\pi^{-1}$ has stabilizer $G\cap\pi S_\lambda\pi^{-1}$, and the size of its double coset is $\lvert G\rvert\,\lvert S_\lambda\rvert/\lvert G\cap\pi S_\lambda\pi^{-1}\rvert$.
3. The number of isomers is

$$\lvert G\backslash S_n/S_\lambda\rvert=\frac1{\lvert G\rvert}\sum_{g\in G}\lvert\{f\in\Omega_\lambda:f\circ g=f\}\rvert=\big[x_1^{\lambda_1}\cdots x_m^{\lambda_m}\big]\,Z(G)\Big|_{s_k=x_1^k+\dots+x_m^k},$$

where $Z(G)=\frac1{\lvert G\rvert}\sum_{g\in G}\prod_k s_k^{c_k(g)}$ and $c_k(g)$ is the number of $k$-cycles of $g$.

For example, for the tetrahedral skeleton with $G$ the rotation group $A_4$ and $\lambda=(1,1,1,1)$ there are $\lvert A_4\backslash S_4\rvert=2$ isomers, the two enantiomers of a stereocentre $\mathrm{Cabcd}$.

## Context

Graduate mathematical chemistry. Ruch, Hässelbarth and Richter proposed double cosets as the class concept and nomenclature principle for isomers, unifying constitutional and stereochemical isomerism; the counting formula recovers Pólya's enumeration for a fixed content of ligands.

## Depends on

None.

## Proof depends on

None.

## Expansion

$S_n$ acts transitively on $\Omega_\lambda$ by $\pi\cdot f=f\circ\pi^{-1}$ with stabilizer $S_\lambda$ at $f_0$, giving the equivariant bijection; restricting the left action to $G$, orbits on $S_n/S_\lambda$ are double cosets. The stabilizer of $\pi S_\lambda$ in $G$ is $G\cap\pi S_\lambda\pi^{-1}$, and the double coset $G\pi S_\lambda$ is the union of the $G$-orbit of $\pi S_\lambda$, of size $[G:G\cap\pi S_\lambda\pi^{-1}]$, each coset having $\lvert S_\lambda\rvert$ elements. Burnside's lemma gives the average number of fixed points, and a map is fixed by $g$ iff it is constant on the cycles of $g$, whose generating function by content is $\prod_k(x_1^k+\dots+x_m^k)^{c_k(g)}$. Missing prerequisites on the graph: group actions on cosets and double cosets, Young subgroups, Burnside's lemma, and the cycle index of a permutation group.

## Sources

- Ernst Ruch, Werner Hässelbarth and Bernd Richter, *Doppelnebenklassen als Klassenbegriff und Nomenklaturprinzip für Isomere und ihre Abzählung*, Theoretica Chimica Acta 19 (1970), no. 3, 288–300. <https://doi.org/10.1007/bf00532233>
