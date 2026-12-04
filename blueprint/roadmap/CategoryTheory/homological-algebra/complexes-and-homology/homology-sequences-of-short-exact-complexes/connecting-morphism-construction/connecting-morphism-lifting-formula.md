# The native lifting formula for the connecting morphism

Let $\mathcal C$ be an abelian category, let $S:K_1\xrightarrow fK_2\xrightarrow gK_3$ be a short exact sequence of homological complexes with shape $c$ on $I$, and let $c.\mathrm{Rel}(i,j)$. For an object $U$ and maps $x_3:U\to(K_3)_i$, $x_2:U\to(K_2)_i$, $x_1:U\to(K_1)_j$ satisfying $d x_3=0$, $g_i x_2=x_3$ and $f_jx_1=d x_2$, the induced cycle-class maps satisfy $\delta\circ[x_3]=[x_1]$. The class maps use the native cycle lifts and homology projections; $x_1$ is a cycle, with its outgoing index chosen as $c.\mathrm{next}(j)$. No cycle condition is imposed on $x_2$.

## Sources

- [Fixed native construction or theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologySequence.lean#L320), `CategoryTheory.ShortComplex.ShortExact.δ_eq`, with the complete surrounding signature guards.
