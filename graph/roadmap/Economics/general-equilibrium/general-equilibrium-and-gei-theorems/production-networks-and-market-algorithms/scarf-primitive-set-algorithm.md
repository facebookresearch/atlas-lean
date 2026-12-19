# Scarf primitive set algorithm for fixed points

Scarf's algorithm pivots through primitive sets, replacing one vector at a time, and always ends at a completely labeled primitive set; with the fixed-point labeling on finer grids these sets converge to fixed points and approximate Walrasian equilibria.

**Setting.** Use slack vectors $x^1,\dots,x^n$, points $x^{n+1},\dots,x^k\in S$ satisfying nondegeneracy, primitive sets and a labeling $\ell$ with $\ell(i)=i$ for $i\le n$, as on the companion definition page, with $n\ge 2$.

**Theorem (Scarf 1967).** (i) Replacement: for a primitive set and any of its members, unless the remaining $n-1$ vectors are all slack vectors, there is exactly one other vector whose insertion yields a primitive set. (ii) Termination: starting from the primitive set $\{x^2,\dots,x^n,x^{j^*}\}$, with $x^{j^*}$ maximizing the first coordinate among $j>n$, and repeatedly removing the old vector carrying the duplicated label, the procedure never cycles and ends after finitely many steps at a completely labeled primitive set. (iii) Approximation: let $f:S\to S$ be continuous, use the fixed-point labeling, and take point sets whose mesh tends to $0$. If $C_m$ is the completely labeled primitive set found at stage $m$ and $z_m$ the componentwise minimum of $C_m$, then every limit point $x^*$ of $(z_m)$ satisfies

$$
f(x^*)=x^*.
$$

**Remarks.** Applied to a continuous price map built from excess demand, (iii) yields price vectors with approximately zero excess demand.

## Expansion

- Prove the replacement lemma from nondegeneracy by identifying which coordinate minimum is lost and selecting the unique point that restores primitivity.
- Build the graph whose nodes are primitive sets with labels containing $\{2,\dots,n\}$ and whose edges are replacements of a duplicated label; nodes have degree two except the start and completely labeled sets.
- Conclude by a parity argument that the path from the start ends at a completely labeled set.
- As mesh tends to $0$, completely labeled sets shrink, and each label $i$ gives $f_i\ge x_i$ in the limit; summing coordinates gives equality.

## Depends on

- [Primitive set and Scarf labeling](primitive-set-scarf-labeling.md)

## Proof depends on

None.

## Sources

- Scarf, H. (1967). The approximation of fixed points of a continuous mapping. *SIAM Journal on Applied Mathematics* 15, 1328-1343.
- Scarf, H. (with T. Hansen) (1973). *The Computation of Economic Equilibria*. Yale University Press; related record: [review of the monograph in *The Economic Journal* 84 (1974), 987](https://doi.org/10.2307/2230583).
