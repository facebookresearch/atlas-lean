# The Euler form of a quiver

Let $Q$ be a finite quiver with vertex set $I$ and arrow set $H$. Write $s(h)$ and $t(h)$ for the start and end of the arrow $h$. The **Euler form** pairs two real vectors $x,y\in\mathbb R^I$ by

$$
\langle x,y\rangle_Q=\sum_{i\in I}x_i y_i-\sum_{h\in H} x_{s(h)}y_{t(h)}.
$$

## Depends on

- [Finite Quiver](../../../AlgebraicGeometry/group-schemes/torsors-and-quotients/quiver-git/finite-quiver.md)

## Sources

- M. Brion, [“Representations of quivers”](https://www-fourier.univ-grenoble-alpes.fr/~mbrion/notes_quivers_rev.pdf), in *Geometric Methods in Representation Theory I*, author’s copy, §1.4, Definition 1.4.4 and equation (1.4.5), p. 21.
