# Stage solutions near the initial state

Let $(A,b,c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md), let $k\ge1$ be an integer, let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be of class $C^k$ and let $(t_0,y_0)\in\mathbb R\times\mathbb R^d$. There are $h_0>0$, $\rho>0$ and functions $g_1,\dots,g_s:(-h_0,h_0)\to\mathbb R^d$ of class $C^k$ with $g_i(0)=y_0$ such that for every $h$ with $|h|<h_0$ the family $(g_1(h),\dots,g_s(h))$ is the only solution of the stage equations for the step $h$ with $|g_i(h)-y_0|<\rho$ for all $i$.

Consequently the step $y_1(h)=y_0+h\sum_ib_if(t_0+c_ih,g_i(h))$ is a function of $h$ of class $C^k$ with $y_1(0)=y_0$. No global Lipschitz condition is needed, but solutions of the stage equations far from $y_0$ are not excluded.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): at $h=0$ the stage equations read $g_i=y_0$, and their derivative in $(g_1,\dots,g_s)$ is the identity.
- [Regularity of a composite](../../../../calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md): the map whose zeros are the solutions of the stage equations, and the step $y_1$, are of class $C^k$.

## Related topics

- [Solvability of the Runge–Kutta stage equations](../solvability-of-the-runge-kutta-stage-equations.md): a global statement for fields that are Lipschitz continuous in the state, with an explicit bound on the step.

## Expansion

A good expansion:

- checks the statement against the source credited below, which has a field that is Lipschitz continuous in the state and steps $h\ge0$ below a bound that depends on the Lipschitz constant, and against a source that states a local version for a field of class $C^k$, if there is one, with an exact theorem and page;
- gives a page to the map whose zeros are the solutions of the stage equations, with its class $C^k$ and its derivative in $(g_1,\dots,g_s)$ at $h=0$;
- gets $h_0$ and $\rho$ from the neighbourhoods of the implicit function theorem.

## Sources

The main result is derived here. The following source is credited only for the version with a field that is Lipschitz continuous in the state.

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, Theorem 3.8 and the remark after it on the differentiability of the stages in $h$, pp. 36–37. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
