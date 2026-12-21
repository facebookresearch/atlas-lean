# Shooting method for two-point boundary value problems

Let $a < b$ and $A, B \in \mathbb{R}$, let $f : \mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}$ be continuously differentiable, and suppose that for every $s \in \mathbb{R}$ the initial value problem

$$u'' = f(x, u, u'), \qquad u(a) = A, \quad u'(a) = s$$

has a solution $u(\cdot\,; s)$ on $[a, b]$. It is then unique, because $f$ is Lipschitz on compact sets and solutions of initial value problems with a locally Lipschitz field are unique (in Mathlib, [ODE_solution_unique_of_mem_Icc_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L194 "ODE_solution_unique_of_mem_Icc_right"), applied to the first-order system for $(u, u')$ on a compact neighborhood of the two solutions). Let $\varphi(s) = u(b; s) - B$ be the *shooting function*. Then:

1. A function $y \in C^2[a, b]$ solves the boundary value problem $y'' = f(x, y, y')$ on $[a, b]$, $y(a) = A$, $y(b) = B$, if and only if $y = u(\cdot\,; s)$ for some $s$ with $\varphi(s) = 0$, and then $s = y'(a)$. So $s \mapsto u(\cdot\,; s)$ is a bijection from the zeros of $\varphi$ onto the solutions of the boundary value problem.

2. $\varphi$ is continuously differentiable, with $\varphi'(s) = \xi(b)$, where $(\xi, \eta)$ solves the linear variational problem

    $$\xi' = \eta, \qquad \eta' = p(x)\,\xi + q(x)\,\eta, \qquad \xi(a) = 0, \quad \eta(a) = 1,$$

    with $p(x) = \partial_u f(x, u(x; s), u'(x; s))$ and $q(x) = \partial_{v} f(x, u(x; s), u'(x; s))$, $\partial_v$ denoting the derivative in the third argument.

So any root-finding method applies to $\varphi$: bisection once $\varphi(s_1) < 0 < \varphi(s_2)$, or Newton's method $s_{n+1} = s_n - \varphi(s_n)/\varphi'(s_n)$, where each evaluation integrates the initial value problem together with its variational equation. When the initial value problem is sensitive to $s$, multiple shooting over a subdivision of $[a, b]$ is used instead.

## Depends on

## Proof depends on

- [The endpoint map of a control system is differentiable, with the linearization as derivative](../../../control-theory/nonlinear-controllability-and-stabilisation/the-endpoint-map-of-a-control-system-is-differentiable-with-the-linearization-as-derivative.md): applied without control to the first-order system for $(x, u, u')$, it gives part 2.

## Related topics

- [Bisection method](../../nonlinear-equations-and-optimisation-methods/bisection-method/README.md)
- [Newton's method](../../nonlinear-equations-and-optimisation-methods/newton-s-method/README.md)

## Sources

- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical Institute, University of Oxford, version of 2 March 2022, Section 6.1: the problem (97), the initial value problem (98)–(99), the shooting equation (100), bisection (Section 6.1.1), the Newton–Raphson iteration (101) with the variational problem (102)–(103) for $\xi = \partial u/\partial s$, and multiple shooting (107)–(109). <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 10.2, "Shooting". <https://fncbook.com/shooting>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, uniqueness of solutions of ODEs with a field Lipschitz in the state: [ODE_solution_unique_of_mem_Icc_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L194 "ODE_solution_unique_of_mem_Icc_right").
