# Termination and correctness of the simplex method with Bland's rule

For a linear program in standard form, each pivot of the simplex method preserves the set of feasible solutions and the objective function. With Bland's rule, which chooses the entering and the leaving variable of smallest index among the eligible ones, the simplex method terminates. Together with a first phase on an auxiliary program, which decides feasibility and finds an initial basic feasible solution, it reports that the program is infeasible, reports that it is unbounded, or returns an optimal basic feasible solution whose final reduced costs certify its optimality. Bland's anti-cycling theorem and the optimality and unboundedness criteria of the simplex method are stated in [Polyhedral combinatorics and linear programming](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/README.md). The pages follow M. Goemans, *Linear programming*, lecture notes for 18.310 Principles of Discrete Applied Mathematics, MIT OpenCourseWare, Fall 2013, §2.

- [Correctness of the two-phase simplex method with Bland's rule](correctness-of-the-two-phase-simplex-method.md)
- [Elementary row operations and pivots preserve the solutions of a linear system](pivot-preserves-the-solutions-of-a-linear-system.md)
- [Phase I auxiliary program](phase-i-auxiliary-program.md)
- [A negative Phase I optimum shows infeasibility](negative-phase-i-optimum-shows-infeasibility.md)
- [Driving the artificial variables out of an optimal Phase I basis](driving-artificial-variables-out-of-the-basis.md)
