# Reading the approximation bound from the basis model

The [sharp complementation theorem](sharp-bap-basis-complementation.md) gives, for every $\epsilon>0$, an isometric copy with a contractive left inverse in a basis space whose projection bounds are $c\le\lambda+\epsilon$ and $c_a\le\lambda$. The same $\lambda$ is recoverable from such a model, even from just one choice of $\epsilon$: if $T_k$ are the coordinate truncations and $i,p$ are the inclusion and left inverse, put $t_k=1$ when $\|T_k\|\le\lambda$ and $t_k=\lambda/\|T_k\|$ otherwise. Since $\limsup_k\|T_k\|\le\lambda$, $t_k\to1$. The operators $pt_kT_ki$ have finite rank and norm at most $\lambda$; they converge pointwise to $I_E$ because $T_ki(x)\to i(x)$ and $pi=I_E$. The common bound gives [uniform convergence on compact sets](../../bounded-pointwise-compact-uniform-convergence.md). Thus the comparison recovers the original $\lambda$-BAP, not merely BAP with some finite constant. Normalizing the basis does not change its projections.

## Sources

- J. Mujica and D. M. Vieira, [Schauder bases and the bounded approximation property in separable Banach spaces](https://doi.org/10.4064/sm196-1-1), *Studia Mathematica* 196(1) (2010), 1–12, Theorem 1.2 and the definition of $\lambda$-BAP, p. 2.
- J. Bonet, [The Bounded Approximation Property in Fréchet Spaces](https://jbonet.webs.upv.es/wp-content/uploads/2012/12/SeminarBAP2012_revised1.pdf), Proposition 1.16(1), p. 4; apply the projection–approximation–inclusion calculation to the Banach norm.
