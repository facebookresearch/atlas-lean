# Schwenk's theorem on cospectral trees

Almost every tree has a non-isomorphic cospectral mate: the proportion of $n$-vertex trees sharing their adjacency characteristic polynomial with some non-isomorphic tree tends to $1$ as $n\to\infty$.

For $n\ge1$ let $\mathcal T_n$ be the set of isomorphism classes of trees on $n$ vertices and let $\mathcal C_n\subseteq\mathcal T_n$ consist of those classes $[T]$ for which some tree $T'\not\cong T$ on $n$ vertices has the same adjacency characteristic polynomial, $\det(xI-A(T'))=\det(xI-A(T))$. Then

$$\lim_{n\to\infty}\frac{|\mathcal C_n|}{|\mathcal T_n|}=1.$$

The smallest cospectral pair of trees has $8$ vertices, with common characteristic polynomial $x^8-7x^6+9x^4$; for $n\le7$, $\mathcal C_n=\varnothing$.

## Context

Graduate spectral graph theory. In chemistry, cospectral (isospectral) molecular graphs have identical Hückel spectra, so spectra cannot distinguish isomers in general; Schwenk showed that for acyclic skeletons this failure is the rule rather than the exception.

## Depends on

None.

## Proof depends on

- [Sachs' coefficient theorem for molecular characteristic polynomials](sachs-coefficient-theorem.md)

## Expansion

Limb lemma: if $T$ has a vertex $v$ and $T'$ a vertex $v'$ with $\phi(T)=\phi(T')$ and $\phi(T-v)=\phi(T'-v')$, then for any rooted tree $R$ the coalescences $T\cdot_vR$ and $T'\cdot_{v'}R$ are cospectral, by the recursion $\phi(G\cdot_v H)=\phi(G)\phi(H-u)+\phi(G-v)\phi(H)-x\phi(G-v)\phi(H-u)$. Schwenk exhibits a fixed small rooted tree $(T_0,v)$ with two non-equivalent roots $v,v'$ having $\phi(T_0-v)=\phi(T_0-v')$; a tree containing $T_0$ as a limb at $v$ gets a cospectral mate by re-rooting the limb at $v'$, non-isomorphic for all but a negligible fraction. The probabilistic input is that the proportion of $n$-vertex trees containing a given limb tends to $1$, from Pólya's enumeration and the asymptotics of tree counts. The $n=8$ data follow from Sachs' theorem or direct computation over the $23$ trees on $8$ vertices. Lean ingredients: the coalescence recursion for characteristic polynomials, the explicit limb pair, and the asymptotic enumeration of trees containing a fixed limb.

## Sources

- Allen J. Schwenk, *Almost all trees are cospectral*, in *New Directions in the Theory of Graphs* (F. Harary, ed.), Academic Press, 1973, 275–307.
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
