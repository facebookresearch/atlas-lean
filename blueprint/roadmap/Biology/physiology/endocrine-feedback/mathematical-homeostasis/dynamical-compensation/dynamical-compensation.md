# Dynamical compensation

A parametrized input–output system has dynamical compensation with respect to a parameter when, started from its parameter-dependent initial state, it gives exactly the same output for every input whatever the parameter's value. In control-theoretic terms the parameter is structurally unidentifiable from input–output data.

**Definition.** Let $X\subseteq\mathbb R^n$, $U\subseteq\mathbb R^m$, $Y\subseteq\mathbb R^q$ and $P\subseteq\mathbb R^s$ be the sets of states, input values, outputs and parameters. A *parametrized initialized family of systems* is

$$\dot x(t)=f\bigl(x(t),u(t),p\bigr),\qquad y(t)=h\bigl(x(t),u(t),p\bigr),\qquad x(0)=\xi_p,\qquad t\ge0,$$

with $f$, $h$ given functions and $p\mapsto\xi_p\in X$ an initial state for each parameter, such that for every piecewise continuous input $u:[0,\infty)\to U$, every initial state $\xi$ and every $p\in P$ the initial-value problem has a unique solution $\varphi(t,\xi,u,p)$ in $X$; write $\psi(t,\xi,u,p)=h(\varphi(t,\xi,u,p),u(t),p)$ for the output. The family has **dynamical compensation** with respect to $p$ (is *$P$-invariant*) if

$$\psi(t,\xi_p,u,p)=\psi(t,\xi_q,u,q)\qquad\text{for all }t\ge0,\ \text{all inputs }u,\ \text{all }p,q\in P .$$

In the physiological setting where the notion was introduced, $0\in U$ and the initial state is the steady state for zero input, $f(\xi_p,0,p)=0$, so that a change of the parameter is followed by full adaptation before the input arrives; the definition is the same with or without this requirement.

## Context

In the setting with steady-state initialization, dynamical compensation requires the same output trajectory for every parameter and every input, including the same steady-state output for zero input. It does not require the internal steady states to coincide or assert convergence after a mid-course parameter switch. Fixing a reference parameter, every system of the family is input–output equivalent to the reference one, which is the structural non-identifiability of $p$ specified above.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition.

## Sources

- O. Karin, A. Swisa, B. Glaser, Y. Dor and U. Alon, "Dynamical compensation in physiological circuits", *Molecular Systems Biology* 12(11) (2016), <https://doi.org/10.15252/msb.20167216>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5147051/>, Results, "Definition of dynamical compensation" (input $u$, output $y(t,s)$, system initially at steady state with $u(0)=0$, output independent of the parameter $s$ for every input) and "Dynamical compensation is not guaranteed by exact adaptation".
- E. D. Sontag, "Dynamic compensation, parameter identifiability, and equivariances", *PLOS Computational Biology* 13(4) (2017) e1005447, <https://doi.org/10.1371/journal.pcbi.1005447>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5398758/>, "Systems and equivalence": Eq (1) (the parametrized initialized family, state, input, output and parameter sets, piecewise continuous inputs, uniqueness of solutions), Eq (2) (the $P$-invariance property), the remark on the steady-state requirement $f(\xi_p,0,p)=0$ of the first source, and Eqs (3)–(4) (input–output equivalence and non-identifiability); displays read in the article's MathML.
