# Canonical filtration of a complex analytic space

Let $X$ be a reduced, locally equidimensional complex analytic space. For a closed analytic subset $Z$ of $X$, $\operatorname{Sing}Z$ is its singular locus. For an irreducible closed analytic subset $C$ of an irreducible closed analytic subset $D$ of $X$, the value of $y\mapsto M_{D,y}$ at a general point of $C$ is the constant value it takes off a suitable nowhere dense closed analytic subset of $C$.

The **canonical filtration** of $X$ is the decreasing sequence $X=F_0\supseteq F_1\supseteq F_2\supseteq\cdots$ of closed analytic subsets defined recursively as follows.

- $F_0=X$.
- $F_1$ is the set of points $x\in X$ such that, for some irreducible component $C$ of $X$ containing $x$, $M_{X,x}$ differs from the value of $M_X$ at a general point of $C$. It equals $\operatorname{Sing}X$.
- For $k\ge2$, $F_k$ is the union of $\operatorname{Sing}F_{k-1}$ and, for each irreducible component $C$ of $F_{k-1}$, of the set of points $x\in C$ at which one of the sequences $M_{X,x}$ and $M_{D,x}$, for $D$ an irreducible component of some $F_i$ with $1\le i\le k-2$ that contains $C$, differs from its value at a general point of $C$.

## Depends on

- [Polar multiplicities of a complex analytic germ](polar-multiplicities-of-an-analytic-germ.md)
- [Polar multiplicities are locally constant off a nowhere dense set](polar-multiplicities-are-generically-constant.md)
- [Polar-multiplicity jump loci in the canonical filtration are closed analytic](polar-multiplicity-jump-loci-in-the-canonical-filtration-are-closed-analytic.md)

## Proof depends on

None.

## Sources

- B. Teissier, "Variétés polaires II: multiplicités polaires, sections planes, et conditions de Whitney", in *Algebraic Geometry (La Rábida, 1981)*, Lecture Notes in Mathematics 961 (Springer, 1982), 314–491, Chapter VI, §2, Proposition 2.1, printed p. 477, and §3, the recursive construction preceding Proposition-Definition 3.1, printed pp. 478–479.
- Lê Dũng Tráng and B. Teissier, "Variétés polaires locales et classes de Chern des variétés singulières", *Annals of Mathematics* 114 (1981), 457–491, (6.1.5)–(6.1.5.1), printed p. 482, where the construction is made for a compact irreducible algebraic variety.
