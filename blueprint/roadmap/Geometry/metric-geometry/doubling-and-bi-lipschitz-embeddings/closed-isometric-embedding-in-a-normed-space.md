# Every metric space is a closed subset of a normed space up to isometry

Every metric space $X$ admits an isometric embedding with closed image in a real normed vector space. The target need not be complete: if $X$ is incomplete, its image cannot be closed in **any Banach space**, since a closed subset of a complete metric space is complete. The image need not be a linear subspace.

Suppose first that $X$ is nonempty and choose $o\in X$. Let $\mathcal F$ be the set of **all nonempty finite subsets** of $X$. For $A\in\mathcal F$ write $d(x,A)=\min_{a\in A}d(x,a)$. Represent $x$ by the function

$$
 f_x(A)=d(x,A)-d(o,A).
$$

The [distance to a set is $1$-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md), so $|f_x(A)|\le d(x,o)$. Thus $f_x$ belongs to the space of bounded real functions on $\mathcal F$ with the supremum norm. The same inequality gives $\|f_x-f_y\|_\infty\le d(x,y)$, and the single coordinate $A=\{x\}$ gives equality. No countable dense subset is needed.

**Which target makes the image closed?** Take $V$ to be the **algebraic** real span of the functions $f_x$, with the inherited norm. Given $g\in V$, choose a finite set $S$ containing $o$ and every point indexing a generator in one finite linear expression for $g$. Then $g(S)=0$: for each such generator $f_s$, both $s$ and $o$ belong to $S$. It is the expression for $g$ that is finite; the functions $f_s$ need not have finite support.

For any $x\in X$ choose $s\in S$ nearest to $x$. Since $f_x(S)=d(x,S)$, evaluation at this one coordinate gives $d(x,s)\le\|f_x-g\|_\infty$. The isometry just proved now gives

$$
 \min_{t\in S}\|g-f_t\|_\infty
 \le \|g-f_s\|_\infty
 \le \|g-f_x\|_\infty+d(x,s)
 \le 2\|g-f_x\|_\infty.
$$

If $g$ is not in the image, the minimum on the left is positive because $S$ is finite and nonempty. The inequality therefore gives a ball about $g$ missing *every* $f_x$. This proves closedness in $V$, not in the whole space of bounded functions. For a singleton $X$, $f_o=0$ and $V=\{0\}$; for empty $X$ the empty map into $\{0\}$ already has closed image.

## Expansion

Statement prerequisites:

- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

Proof prerequisites:

- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md)

## Sources

- R. Arens and J. Eells, Jr., [*On embedding uniform and topological spaces*](https://msp.org/pjm/1956/6-3/pjm-v6-n3-p01-s.pdf#page=2), *Pacific Journal of Mathematics* **6** (1956), 397–403. The opening theorem on p. 397 states the metric result; [§3, pp. 400–401](https://msp.org/pjm/1956/6-3/pjm-v6-n3-p01-s.pdf#page=5) proves it using a space of molecules.
- F. Paulin, [*Topologie, analyse et calcul différentiel*, §1.3, E.5, p. 17](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=17), ENS preliminary edition, 2008–09. The exercise proposes the finite-set distance functions and asks for the closed realisation. The finite-set estimate above proves that last step in this model.
