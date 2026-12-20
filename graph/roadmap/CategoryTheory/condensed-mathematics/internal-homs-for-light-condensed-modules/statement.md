# Internal homs for light condensed modules

Fix a universe $u$ and a commutative ring $R$ in $u$. Light condensed $R$-modules are sheaves of $R$-modules in $u$ on the coherent site of light profinite spaces in $u$. For two such modules $M$ and $N$, $M\otimes_R N$ is the sheafification of the sectionwise tensor product $S\mapsto M(S)\otimes_R N(S)$. The sectionwise tensor product need not itself be a sheaf. For each $M$, tensoring on the left by $M$ has a right adjoint, the internal hom $[M,-]$. Thus for light condensed $R$-modules $N$ and $P$, maps $M\otimes_R N\to P$ correspond naturally to maps $N\to[M,P]$.

Source: Mathlib, [Closed monoidal structure on light condensed modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Monoidal.lean#L55 "LightCondensed.instMonoidalClosedLightCondMod").
