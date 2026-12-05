# Unsatisfying Linear Subsystem Feasible

An instance (`MinimumWeightSolutionToLinearEquationsInstance`, as for MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS) is a triple $(n, X, K)$: the number $n$ of variables, a list $X$ of equations, each a pair $(a, \beta)$ of a row $a$ of encoded integers and an encoded integer $\beta$, and the bound $K$; a missing entry of a short row reads as $0$. Some rational `x` leaves at most `K` equations unsatisfied: the equations `(a, β)` with
`a · x ≠ β` number at most `K`.
