# Double ramification cycle from rubber stable maps

Let $g,n\geq0$ be integers with $2g-2+n>0$, and let $A=(a_1,\ldots,a_n)\in\mathbb Z^n$ satisfy $\sum_i a_i=0$. Let $\mu$ consist of the positive entries of $A$, let $\nu$ consist of the absolute values of the negative entries, and set $I=\{i:a_i=0\}$. The two profiles $\mu$ and $\nu$ are partitions of the same degree $D$, and their parts retain their marking labels. For $D=0$ both profiles are empty.

The rubber moduli stack $\overline{\mathcal M}_{g,I}(\mathbb P^1,\mu,\nu)^{\sim}$ parametrizes stable relative maps from connected nodal curves of arithmetic genus $g$ to chains of projective lines with distinguished ends $0$ and $\infty$. The labeled relative markings at the two ends have contact orders $\mu$ and $\nu$, respectively; the markings in $I$ are ordinary markings. At a source node above an internal target node the two branches have equal contact order on their respective target branches. Rubber maps are considered up to target automorphisms fixing the ends and the chain nodes, so the scalings of the components of the target are not part of the data. Stability requires the map, with its markings and with these target automorphisms allowed, to have finite automorphism group.

Let $\epsilon$ be the stabilization morphism to $\overline{\mathcal M}_{g,n}$ which forgets the map and target, keeps all $n$ labeled markings, and stabilizes the source. The relative virtual fundamental class has dimension $2g-3+n$. The double ramification cycle is

$$
\mathrm{DR}_g(A)=\epsilon_*\bigl[\overline{\mathcal M}_{g,I}(\mathbb P^1,\mu,\nu)^{\sim}\bigr]^{\mathrm{vir}}\in A^g(\overline{\mathcal M}_{g,n})_{\mathbb Q}.
$$

The superscript $g$ denotes codimension: the stable-curve stack has dimension $3g-3+n$.

## Depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal M}_{g,n}$](../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)

## Remarks

For $A\ne0$, a smooth marked curve $(C;p_1,\ldots,p_n)$ admits a map to the unexpanded rubber target with these profiles precisely when $\mathcal O_C(\sum_i a_i p_i)\cong\mathcal O_C$. Indeed, a rational function with divisor $\sum_i a_i p_i$ gives the map, and on a connected smooth projective curve the function is unique up to a nonzero scalar. For $A=0$, the degree-zero rubber stack is isomorphic to $\overline{\mathcal M}_{g,n}$, but the virtual class still has codimension $g$ under that isomorphism.

## Sources

- F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, [*Double ramification cycles on the moduli spaces of curves*](https://pmihes.centre-mersenne.org/articles/10.1007/s10240-017-0088-x/), Publ. Math. IHÉS 125 (2017), 221–266, §0.2.4 for the definition, §0.2.2, equation (2), for the smooth locus, and §0.5.3 for degree zero ([open PDF](https://arxiv.org/pdf/1602.04705), pp. 4, 6, and 14).
