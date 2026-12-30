# Hilbert's fifteenth problem: rigorous foundation of Schubert's enumerative calculus

The cohomology ring of the Grassmannian of $k$-dimensional subspaces of $\mathbb{C}^n$ has a basis of Schubert classes, one for each partition whose Young diagram fits in a rectangle with $k$ rows and $n - k$ columns, and the product of two Schubert classes is the class of the intersection of the two Schubert varieties, taken with respect to transverse flags. So the number of subspaces that satisfy given incidence conditions with respect to flags in general position is a coefficient of a product in this ring.

Hilbert asked "to establish rigorously and with an exact determination of the limits of their validity those geometrical numbers which Schubert especially has determined on the basis of the so-called principle of special position, or conservation of number, by means of the enumerative calculus developed by him" (Problem 15, p. 464). The standard modern reading is to give Schubert's calculus a foundation in which its computations are theorems. For conditions on linear subspaces the basis theorem above and Pieri's formula do this, and Kleiman's transversality theorem justifies the principle that the general case of a problem has no multiple solutions, in characteristic $0$. This card covers conditions on linear subspaces, that is, the intersection theory of Grassmannians, and not the other enumerative problems of Schubert's calculus.

## Idea

How many lines in projective space $\mathbb{P}^3$ meet four given lines? Schubert's method is to move the four lines into a special position in which the answer can be seen. Let the first two lines meet in a point $P$ and the last two in a point $Q$, with no other coincidence. A line that meets the first two lines must pass through $P$ or lie in their plane, and likewise for $Q$ and the plane of the last two. This leaves two lines: the line through $P$ and $Q$, and the line in which the two planes meet. The principle of conservation of number then says that the answer is $2$ for four lines in general position as well. The count is right, but the principle is no proof: it does not say which positions are general, or how to count a solution that appears twice. [Bézout's theorem](../degrees-intersections-and-resultants/b-zout-s-theorem/bezout-multiplicity.md) is a count of this kind with a proof: when $n$ hypersurfaces in projective space of dimension $n$ over an algebraically closed field have finitely many common points, the number of these points, each counted with its multiplicity, is the product of the degrees.

The modern answer makes the lines in $\mathbb{P}^3$, which are the $2$-dimensional subspaces of $\mathbb{C}^4$, into the points of a variety $\mathrm{Gr}(4, 2)$ of dimension $4$. The lines that meet a given line form a subvariety of codimension $1$ with a cohomology class $\sigma_1$, and the question becomes the computation of $\sigma_1^4$. Pieri's formula gives $\sigma_1^2 = \sigma_2 + \sigma_{1,1}$, then $\sigma_1^3 = 2 \sigma_{2,1}$ and $\sigma_1^4 = 2 \sigma_{2,2}$, and $\sigma_{2,2}$ is the class of a point. Transversality says that for general lines the four subvarieties meet in exactly that many points, each counted once.

## Statements

- [Basis theorem for Schubert classes](schubert-basis-theorem.md)
- [Pieri's formula](pieri-formula.md): the rule for multiplying a Schubert class by a special one, which determines the ring
- [Kleiman's transversality theorem](kleiman-transversality-theorem.md): general translates meet properly, and transversally in characteristic $0$ when both subvarieties are smooth, which justifies counting each solution once

## In Mathlib

- [The Grassmannian of submodules of a module whose quotient is locally free of a given rank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Grassmannian.lean#L66 "Module.Grassmannian")
- [Semistandard Young tableaux](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Young/SemistandardTableau.lean#L55 "SemistandardYoungTableau")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 15, p. 464. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- S. L. Kleiman, *Problem 15: rigorous foundation of Schubert's enumerative calculus*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 445–482.
- S. L. Kleiman and D. Laksov, *Schubert calculus*, Amer. Math. Monthly 79 (1972), 1061–1082.
- S. L. Kleiman, *The transversality of a general translate*, Compositio Math. 28 (1974), 287–297.
- M. Gillespie, *Variations on a theme of Schubert calculus*, in *Recent Trends in Algebraic Combinatorics*, Association for Women in Mathematics Series 16, Springer, 2019, pp. 115–158; Section 1 for the four lines and for the relation to Hilbert's problem (read in arXiv:1804.08164v3).
