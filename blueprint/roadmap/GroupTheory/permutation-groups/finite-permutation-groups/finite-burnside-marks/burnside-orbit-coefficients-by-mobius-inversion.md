# Möbius inversion of Burnside orbit coefficients

Let a finite group $G$ act on a finite set $X$, and write $f(K)=|X^K|$.
Let $\mu$ be the Möbius function of the poset of all subgroups of $G$.
The number $c_{[H]}$ of orbits isomorphic to $G/H$ is

$$
c_{[H]}=\frac{|[H]|}{|G/H|}\sum_{H\leq K\leq G}\mu(H,K)f(K)
       =\frac{1}{|N_G(H)/H|}\sum_{H\leq K\leq G}\mu(H,K)f(K),
$$

where $|[H]|$ counts the distinct conjugates of $H$. The sum before
normalization counts the points of $X$ whose stabilizer is exactly $H$.

## Proof sketch

The $K$-fixed points are partitioned by their exact stabilizers $L\geq K$.
Inverting the resulting incidence relation gives the exact-stabilizer
count at $H$. Among orbits of type $[H]$, each contributes
$|G/H|/|[H]|=|N_G(H)/H|$ points with stabilizer exactly $H$.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)

## Proof depends on

- [An orbit is in bijection with the cosets of the stabilizer](../../group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)

## Sources

- Anton Betten, Harald Fripertinger, and Adalbert Kerber, *Algebraic Combinatorics via Finite Group Actions*, [“Counting by stabilizer class,” Bayreuth hypertext edition](https://www.mathe2.uni-bayreuth.de/frib/html/book/hyl00_67.html), 19 January 2005: the decomposition of $|X^U|$ by the exact stabilizer $V=G_x$ and the display following “By Moebius Inversion this equation is equivalent to,” before the definition of the Burnside matrix.
