# An increasing quasicentral approximate unit of a closed ideal

Let $J$ be a closed two-sided ideal of a complex C*-algebra $A$. There is an increasing net $(u_\lambda)$ in $J$ with $0\le u_\lambda$ and $\|u_\lambda\|\le 1$ such that

$$
\lim_\lambda\|u_\lambda x-x\|=\lim_\lambda\|xu_\lambda-x\|=0\quad(x\in J),\qquad
\lim_\lambda\|[u_\lambda,a]\|=0\quad(a\in A).
$$

Here $[u,a]=ua-au$. In particular, given finite $F\subset J$, finite $G\subset A$, and $\varepsilon>0$, all three errors are less than $\varepsilon$ on the specified finite sets at every sufficiently large index. Neither $J$ nor $A$ is assumed separable or $\sigma$-unital. The approximation of multiplication is on $J$, whereas quasicentrality is relative to $A$.

## Proof sketch

Start with the increasing positive contractive approximate unit $(e_\alpha)$ of $J$ as a C*-algebra. In any representation $\pi$ of $A$, $\pi(e_\alpha)$ tends strongly to the projection onto $\overline{\pi(J)H}$. Indeed it converges to the identity on the dense span of $\pi(J)H$ in that subspace, and it vanishes on the orthogonal complement. The subspace reduces $\pi(A)$ because $J$ is a two-sided star ideal. The projection therefore commutes with $\pi(A)$. By the GNS realization of positive functionals and the decomposition of bounded linear functionals into linear combinations of positive ones, $[e_\alpha,a]$ tends weakly to zero for every $a\in A$.

For finite $G$, apply real Hahn–Banach separation in the finite product of copies of $A$ to the convex hull of any tail of the tuples $([e_\alpha,a])_{a\in G}$. Weak convergence forces zero into its norm closure. Choose a sufficiently far tail for the two multiplication errors on $F$ as well, and then a finite convex combination $u$ in this tail whose commutator tuple has maximum norm less than $\varepsilon$. Positivity, contractivity and the multiplication bounds survive convex combinations. Any finite collection of previously chosen convex combinations of the $e_\alpha$ is dominated by one $e_\beta$, by directedness of the original indices. Starting beyond $\beta$ permits the new $u$ to dominate them as well. Index the resulting net by admissible quadruples $(F,G,\varepsilon,u)$. Here $F\subset J$ and $G\subset A$ are finite, $\varepsilon>0$, and the witness $u$ is a finite convex combination of elements of the original increasing net $(e_\alpha)$. Admissibility means $\|ux-x\|<\varepsilon$ and $\|xu-x\|<\varepsilon$ for every $x\in F$, and $\|ua-au\|<\varepsilon$ for every $a\in G$. Order these data by inclusion of the finite sets, reverse order of the tolerances, and positive order of the witnesses. The tail construction shows that any two admissible quadruples have a common upper bound: use the unions of the finite sets, the smaller tolerance, and a convex combination from a tail dominating both witnesses. Thus the net of witnesses is increasing and has all three limits.

## Depends on

- [Complex C*-algebras, not necessarily unital](../../operator-algebras/cstar-foundations/cstar-algebra.md)
- [Closed ideal and quotient in a C*-extension](../basic/cstar-extension.md)

## Proof depends on

- [Positive contractive approximate-unit filter](canonical-approximate-unit.md)
- [Approximate unit acts on the left](tendsto-canonical-approximate-unit-mul-r.md)
- [Approximate unit acts on the right](tendsto-canonical-approximate-unit-mul-l.md)
- [GNS vector realization of a state](../../operator-algebras/gns-construction/exists-gns-cyclic-vector.md), applied to the unitization after extending a positive functional and normalizing it
- [Strict separation of a point from a closed convex set](../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Expansion

Realize the ordinary approximate unit of $J$ as an increasing net of positive contractions in the ambient algebra. Construct its strong limit as the ideal-support projection in each representation. Pass from positive functionals to all bounded linear functionals, then prove the simultaneous finite-set estimate for convex tails and the directedness of the increasing choice of witnesses.

## Sources

- William Arveson, [*Notes on extensions of C*-algebras*](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-arveson/1970s/1977_Notes_on_extensions_of_Cstar_algebras.pdf), *Duke Mathematical Journal* 44 (1977), 329–355, §1, Theorem 1 and proof, pp. 330–331. The theorem also treats ideals that are not closed; here the ideal is closed.
- Bruce Blackadar, [*Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*](https://bruceblackadar.com/Mathematics/Cycr.pdf), Springer, 2006, II.4.1.2–II.4.1.4, pp. 85–86, for the increasing ordinary approximate unit applied to $J$ itself and its two-sided action; II.4.3.2, p. 88, for the quasicentral convexification.
