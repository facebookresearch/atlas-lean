# The Adams–Novikov spectral sequence

The $BP$-based Adams resolution of a spectrum builds an Adams tower using the unit of $BP$. The flat Hopf algebroid $(BP_*,BP_*BP)$ describes its algebraic input. For a bounded-below $p$-local spectrum $X$, the usual $BP$-based spectral sequence takes the form

$$E_2^{s,t}=\operatorname{Ext}^{s,t}_{BP_*BP}(BP_*,BP_*X)\Longrightarrow\pi_{t-s}X.$$

The Ext groups are comodule Ext; their cobar complex is assembled from
iterated tensor products of cooperations with $BP_*X$. Its differential
uses the unit, coproduct and coaction. Here $s$ is the cobar degree and
$t$ the internal degree. An Adams tower in general computes the homotopy of its totalization. Here the fibre of $S_{(p)}\to BP$ has vanishing homotopy in degrees $\le0$. Its successive smash powers therefore become arbitrarily connective when smashed with a bounded-below $X$, giving convergence to $X$. The target is $p$-local, not implicitly $p$-complete.

The comodule records strict $p$-typical coordinate changes, so calculations can be organized by invariant height ideals. This is the link between formal groups and stable stems: the $E_2$-page is algebraic, while differentials and extension problems still have to be resolved to find homotopy groups.

## Depends on

- [Stable homotopy groups](../stable-homotopy-theory/stable-homotopy-groups.md)
- [Convergence and extensions](../spectral-sequences/convergence-and-extensions.md)
- [Spectral sequence pages and indexing](../spectral-sequences/pages-and-indexing.md)
- [The Brown–Peterson spectrum](brown-peterson-spectrum.md)
- [Brown–Peterson cooperations](bp-cooperations.md)

## Sources

- Douglas C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://doi.org/10.1090/chel/347), 2nd ed., Chapter 2 and Appendix 1, §2 (the cobar complex A1.2.11).
- Paul G. Goerss, [*The Adams–Novikov Spectral Sequence and the Homotopy Groups of Spheres*](https://arxiv.org/abs/0802.1006), lecture survey for the comodule description and chromatic methods.
- Jacob Lurie, [*The Adams Spectral Sequence for MU*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture9.pdf), Lecture 9, for the tower and Hopf algebroid description.
