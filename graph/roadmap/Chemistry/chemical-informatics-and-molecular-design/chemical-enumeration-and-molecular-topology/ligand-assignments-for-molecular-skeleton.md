# Ligand assignments for a molecular skeleton

A molecular skeleton is a set of sites with a group of site permutations; a ligand assignment of content $\lambda$ places ligands on the sites with prescribed multiplicities, and isomers are the orbits of the group on these assignments.

A *skeleton* with $n\ge1$ sites is the set $X=\{1,\dots,n\}$ together with a subgroup $G\le S_n$, the permutations of sites induced by the symmetry operations allowed to identify molecules (the proper rotations, or all point-group operations when mirror images are identified). Let $\lambda=(\lambda_1,\dots,\lambda_m)$ be a composition of $n$ into positive parts and $L=\{\ell_1,\dots,\ell_m\}$ a set of $m$ ligand types.

- A *ligand assignment of content $\lambda$* is a map $f:X\to L$ with $\lvert f^{-1}(\ell_j)\rvert=\lambda_j$ for every $j$, and $\Omega_\lambda$ is the set of them.
- $S_n$, and so $G$, acts on $\Omega_\lambda$ by $\pi\cdot f=f\circ\pi^{-1}$.
- Two assignments give the same *isomer* if they lie in one $G$-orbit, that is $f'=f\circ g^{-1}$ for some $g\in G$; the set of isomers of content $\lambda$ is $G\backslash\Omega_\lambda$.
- For a fixed $f_0\in\Omega_\lambda$, the *Young subgroup* $S_\lambda=\{\sigma\in S_n:f_0\circ\sigma=f_0\}$ is the stabilizer of $f_0$, isomorphic to $S_{\lambda_1}\times\dots\times S_{\lambda_m}$.

When the order of the ligand types does not matter, $\lambda$ may be sorted into a partition of $n$. For the tetrahedral skeleton, with $G$ the rotation group $A_4$ acting on the four vertices, and four distinct ligands, $\lvert\Omega_{(1,1,1,1)}\rvert=24$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ernst Ruch, Werner Hässelbarth and Bernd Richter, *Doppelnebenklassen als Klassenbegriff und Nomenklaturprinzip für Isomere und ihre Abzählung*, Theoretica Chimica Acta 19 (1970), no. 3, 288–300. <https://doi.org/10.1007/bf00532233>
- Ernst Ruch and Alfred Schönhofer, *Theorie der Chiralitätsfunktionen*, Theoretica Chimica Acta 19 (1970), no. 3, 225–287. <https://doi.org/10.1007/bf00532232>
