# Savageau theorem: steady states of power-law (S-system) biochemical networks solve a linear system in logarithmic coordinates

Steady states of power-law (S-system) biochemical models are found by solving a linear system in logarithmic coordinates, and the steady-state sensitivities are given by an explicit inverse matrix.

Let $x\in(0,\infty)^n$ evolve by $x_i'=\alpha_i\prod_{j=1}^n x_j^{g_{ij}}-\beta_i\prod_{j=1}^n x_j^{h_{ij}}$ with rate constants $\alpha_i,\beta_i>0$ and real kinetic orders $g_{ij},h_{ij}$. Write $A=(g_{ij}-h_{ij})$, $y=\log x$ componentwise and $b_i=\log(\beta_i/\alpha_i)$.

**Theorem (Savageau, 1969).** Under the hypotheses above, $x$ is a positive steady state if and only if $Ay=b$; hence if $\det A\ne0$ there is exactly one positive steady state, and its logarithmic gains with respect to the rate constants are:

$$
\log x^{*}=A^{-1}b,\qquad \frac{\partial\log x^{*}_i}{\partial\log\beta_k}=(A^{-1})_{ik},\qquad \frac{\partial\log x^{*}_i}{\partial\log\alpha_k}=-(A^{-1})_{ik}.
$$

If $\det A=0$ there are either no positive steady states or a positive-dimensional family, according to whether $b$ lies in the range of $A$.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Power-law approximation and the S-system form.
2. Logarithmic change of variables turning the steady-state equations into a linear system.
3. Existence and uniqueness criterion via $\det A$, and the degenerate case.
4. Logarithmic gains by differentiating $\log x^*=A^{-1}b$ (implicit function theorem in the general power-law setting).

## Sources

- [M. A. Savageau, *Biochemical systems analysis. II. The steady-state solutions for an n-pool system using a power-law approximation*, Journal of Theoretical Biology 25(3) (1969), 370-379.](https://doi.org/10.1016/S0022-5193(69)80027-5)
