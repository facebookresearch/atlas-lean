# Hilbert's tenth problem stays undecidable for equations with smooth projective closure

No algorithm decides whether a system of integer polynomial equations has an integer solution, even when the projective closure of the variety it defines over $\mathbb{Q}$ is smooth and geometrically integral.

There is no algorithm that, given $f_1, \dots, f_m \in \mathbb{Z}[x_1, \dots, x_n]$ such that the projective closure of $\operatorname{Spec} \mathbb{Q}[x_1, \dots, x_n]/(f_1, \dots, f_m)$ in $\mathbb{P}^n_{\mathbb{Q}}$ is smooth and geometrically integral over $\mathbb{Q}$, decides whether $f_1(\vec a) = \cdots = f_m(\vec a) = 0$ has a solution $\vec a \in \mathbb{Z}^n$.

## Proof sketch

Solvability of a single polynomial equation in integers is undecidable: the halting set of a suitable machine is Diophantine over the natural numbers, and Lagrange's four-square theorem passes from natural numbers to integers. The smooth hypersurface with the same integer solvability, re-embedded so that its projective closure is smooth, gives an equivalent system over $\mathbb Z$: the closed re-embedding is over $\mathbb Z$ and preserves the set of integral points; its projective closure is geometrically integral, as the closure of the geometrically integral affine hypersurface.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/varieties-over-a-field/is-variety.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Projectivity over a field](../../not-yet-classified/projective-space/is-projective.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [A smooth hypersurface with the same integer solvability](smooth-hypersurface-with-the-same-integer-solvability.md)
- [Re-embedding an affine scheme so that its projective closure is smooth](reembedding-an-affine-scheme-with-smooth-projective-closure.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Lagrange's four-square theorem](../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Corollary 4.3 and the sentence before it.
