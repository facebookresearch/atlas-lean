# Reorientation and reorientation classes of oriented matroids

Reorienting an oriented matroid $M$ on a subset $A \subseteq E$ negates the sign of every coordinate in $A$ across all circuits, vectors, covectors, and topes, partitioning oriented matroids on $E$ into reorientation classes that preserve the underlying matroid and duality.

Let $E$ be a finite set and let $A \subseteq E$. For any signed set $X \in \{+, -, 0\}^E$, the **reorientation** ${}_{-A} X$ of $X$ on $A$ is defined coordinatewise by

$$
({}_{-A} X)(e) = \begin{cases} -X(e) & \text{if } e \in A, \\ X(e) & \text{if } e \in E \setminus A. \end{cases}
$$

Given a finite oriented matroid $M$ on $E$ with signed circuits $\mathcal{C}$, covectors $\mathcal{L}$, and rank-$r$ chirotope $\{\chi, -\chi\}$, the **reoriented oriented matroid** ${}_{-A} M$ has signed circuits ${}_{-A} \mathcal{C} = \{{}_{-A} X : X \in \mathcal{C}\}$, covectors ${}_{-A} \mathcal{L} = \{{}_{-A} Y : Y \in \mathcal{L}\}$, and chirotope

$$
({}_{-A} \chi)(x_1, \dots, x_r) = (-1)^{|\{x_1, \dots, x_r\} \cap A|}\,\chi(x_1, \dots, x_r)
$$

on $r$-tuples of distinct elements (and $0$ on tuples with repeated entries).

Reorientation defines an action of the elementary abelian 2-group $(\mathbb{Z}/2\mathbb{Z})^E$ on the set of oriented matroids on $E$: ${}_{\emptyset} M = M$, ${}_{-A}({}_{-B} M) = {}_{-(A \triangle B)} M$, and $({}_{-A} M)^* = {}_{-A}(M^*)$ with respect to the [exact dual](exact-dual-oriented-matroid.md). An orbit $[M] = \{{}_{-A} M : A \subseteq E\}$ under this action is called a **reorientation class**. Geometrically, reorienting a realizable vector configuration $(v_e)_{e \in E}$ on $A$ replaces $v_e$ by $-v_e$ for $e \in A$, leaving the unoriented projective hyperplane arrangement unchanged while flipping the positive half-spaces of hyperplanes in $A$.

Within a reorientation class, an oriented matroid $M$ is **acyclic** if it has no positive signed circuit ($X \in \mathcal{C} \implies X^- \neq \emptyset$, equivalently $(+, \dots, +) \in \mathcal{L}$), and **totally cyclic** if every element $e \in E$ belongs to a positive signed circuit of $M$ (equivalently $(+, \dots, +) \in \mathcal{V}$).

## Depends on

- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Chirotope and Grassmann–Plücker axioms](chirotope-and-grassmann-plucker-axioms.md)
- [Covector, vector, and tope axioms for oriented matroids](covector-and-tope-axioms.md)
- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)

## Proof depends on

None.

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§3.1, 3.4, and 3.5, <https://doi.org/10.1017/CBO9780511586507>.
- Michel Las Vergnas, "Convexity in oriented matroids", *Journal of Combinatorial Theory, Series B* 29(2) (1980), 231–243, <https://doi.org/10.1016/0095-8956(80)90082-9>.
