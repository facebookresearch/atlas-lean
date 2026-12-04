# Landweber exact functor theorem

Let $R$ be an even-graded commutative $MU_*$-algebra. At each prime $p$, pull the complex cobordism formal group law back to $R_{(p)}$ and take its $p$-typical coordinate. Write $v_0=p$ and let $v_i$ for $i\geq 1$ be the images in $R_{(p)}$ of the corresponding universal $p$-typical generators. The Landweber condition requires multiplication by $v_n$ on

$$
R_{(p)}/(v_0,\ldots,v_{n-1})
$$

to be injective for every $n\geq 0$; for $n=0$ the ideal is zero.

Under this condition, $X\mapsto MU_*(X)\otimes_{MU_*} R$ is a generalized homology theory. The key is exactness of tensoring on the comodules over the cobordism cooperations that occur in homology. The criterion isolates the quotients associated to the successive height conditions.

## Expansion

For the $p$-local proof, establish the Landweber filtration theorem for finitely presented $BP_*BP$-comodules, with successive quotients shifted copies of $BP_* /(p,v_1,\ldots,v_{n-1})$. Use the short exact sequences given by multiplication by $v_n$ on these quotients to deduce the required vanishing of $\operatorname{Tor}_1^{BP_*}$. Then pass to all homology comodules using filtered colimits, compare the $BP$ and $MU_{(p)}$ comodule calculations, and check exactness prime by prime for $MU$.

## Depends on

- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology.md)
- [p-typical formal group laws](p-typical-formal-groups.md)
- [Complex cobordism](complex-cobordism.md)
- [Quillen's theorem on complex cobordism](quillen-theorem.md)

## Proof depends on

- [Complex cobordism cooperations](mu-cooperations.md)
- [Brown–Peterson cooperations](bp-cooperations.md)
- [Cartier p-typification by a strict coordinate change](bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/cartier-p-typification.md)
- [The split p-typical Lazard coefficient map](bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/p-typical-lazard-retract.md)

## Sources

- P. S. Landweber, [“Homological properties of comodules over $MU_*(MU)$ and $BP_*(BP)$”](https://www.jstor.org/stable/2373808), *Amer. J. Math.* **98** (1976), 591–610.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., §4.2, pp. 115–116.
- Jacob Lurie, [*The Landweber Exact Functor Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture16.pdf), Lecture 16, Theorem 1, for the integral flatness criterion.
- Jacob Lurie, [*Phantom Maps*](https://www.math.ias.edu/~lurie/252xnotes/Lecture17.pdf), Lecture 17, p. 2, opening paragraph before Theorem 6, for the integral topological functor with an even-graded module and the regularity condition at every prime.
