# A smooth hypersurface with the same integer solvability

An algorithm turns any nonconstant integer polynomial into a polynomial in one more variable that has an integer zero exactly when the first does, defines a smooth geometrically integral affine hypersurface over $\mathbb{Q}$, and has twice its degree.

There is an algorithm that, given a nonconstant $f \in \mathbb{Z}[x_1, \dots, x_n]$, constructs $F \in \mathbb{Z}[x_1, \dots, x_{n+1}]$ such that:

1. $f(\vec a) = 0$ has a solution $\vec a \in \mathbb{Z}^n$ if and only if $F(\vec b) = 0$ has a solution $\vec b \in \mathbb{Z}^{n+1}$;
2. the affine variety $\operatorname{Spec} \mathbb{Q}[x_1, \dots, x_{n+1}]/(F)$ is smooth and geometrically integral;
3. $\deg F = 2 \deg f$ (total degree).

## Proof sketch

Use $F=c(y^2-y)+f(x)^2$ with positive integer $c$. Nonnegativity on integer inputs and the choices $y=0,1$ give equivalence of integer solvability. Its total degree is $2\deg f$ because $f$ is nonconstant and the terms in $y$ do not cancel its leading terms. The Jacobian equations for a singular point force $y=1/2$, $f(x)^2=c/4$, and $df(x)=0$. In characteristic zero a polynomial has only finitely many critical values: its restriction has zero differential on the smooth locus of each irreducible component of its critical locus, and therefore is constant on that component. Equivalently, Poonen uses Bertini for the pencil. Thus only finitely many $c$ are bad; test the defining polynomial and its partial derivatives for a common geometric zero, for example with a Gröbner basis over $\mathbb Q$.

For such a $c$, setting $w=c(2y-1)$ gives $w^2-(c^2-4cf^2)$. Over $\overline{\mathbb Q}$ reducibility of this monic quadratic would make it $(w-h)(w+h)$ for a nonconstant polynomial $h$. At a zero of $h$ with $w=0$, the hypersurface would be singular. Thus it is geometrically integral.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/varieties-over-a-field/is-variety.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Lemma 4.1 with its proof (which cites Hartshorne, Remark III.10.9.2, for Bertini's theorem).
