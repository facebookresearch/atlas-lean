# Quasi-coherent module sheaves

Fix a site (a category with a Grothendieck topology), a sheaf of rings $R$ and a sheaf $M$ of $R$-modules. Let the site objects lie in universe $v$, and the section rings and module carriers in universe $u$. On each slice, assume the inclusion of sheaves of abelian groups in $u$ into presheaves has a left adjoint (weak sheafification). It must invert exactly those maps for which equal images imply equality locally on a cover and target sections lift locally on a cover. The sheaf $M$ is quasi-coherent precisely when it has the following data. There must exist objects $X_i$, indexed in $v$, that cover the whole site: on every object the sieve of arrows whose domains map to some $X_i$ is covering. No terminal object of the site is required. On the slice over each $X_i$, choose generating sections of the restricted module and generating sections of the kernel of the resulting map from the free module sheaf to that restriction. Both the generator and relation index types lie in $u$. Here sections generate if their map from the free sheaf is an epimorphism.

## Idea

The two free sheaves encode generators and relations locally. Neither index set needs to be finite.

## Statements

- [Quasi-coherent module sheaves — definition](statement.md) (`SheafOfModules.IsQuasicoherent`)
