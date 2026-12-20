# Termination problems for multipath linear-constraint loops

Fix $D$ equal to $\mathbb Z$, $\mathbb Q$ or $\mathbb R$. A multipath linear-constraint loop on $D^n$ has a finite list of paths. For $x,y\in D^n$, a step from $x$ to $y$ is possible exactly when there is a path $i$ for which

$$
B_i x\le b_i,\qquad A_i\binom{x}{y}\le c_i.
$$

The first system is the guard and the second is the update. Their coefficients are rational, with $p_i$ rows of width $n$ and $q_i$ rows of width $2n$, respectively, and matching right-hand sides. All inequalities are componentwise. Over the integers both states must be integral; over the reals the same constraints are tested on real vectors. An affine update prescribes $y=M_i x+d_i$ for a rational square matrix and vector of dimension $n$. Guards are mutually exclusive if no $x\in D^n$ satisfies the guards at two distinct path indices.

An infinite execution is a sequence $(x_t)_{t\in\mathbb N}$ in $D^n$ with a step from $x_t$ to $x_{t+1}$ for every $t\ge 0$. Both problems ask whether there is **no** such sequence with $x_0\in S$:

- For universal termination the input is the loop alone and $S=D^n$.
- For termination from a given initial set the input also includes rational inequalities $Hx\le h$ defining $S$ in $D^n$. Only the first state is subject to these inequalities. An empty $S$ allows no start. A specified integer point $s$ can be given by $x=s$.

**Encoding convention for these pages.** The input starts with the dimension $n$ and the path count $k$, both nonnegative integers. With no paths there are no steps; in dimension zero the state is the empty tuple. For each path in order write $p_i,q_i,B_i,b_i,A_i,c_i$, with $p_i,q_i>0$. In the initial-set problem append the row count of $H$ and then $H,h$. Zero initial rows impose no restriction. Write matrices by rows and vectors in coordinate order. For each equality write first the $\le$ inequality and then its reverse, negating both sides to use $\le$ again. An affine update uses the rows of $-M_i x+y=d_i$; use $0\le 0$ for a vacuous guard or update.

Write a natural number with binary expansion $w$ (no leading zeros, zero written as $0$) as $1^{|w|}0w$. Write a rational as the sign bit of its numerator ($1$ for negative), then the magnitude and the positive denominator in lowest terms, using that natural-number code. Concatenate the fields and prefix a single $1$ to obtain the binary representation of the input number.

## Depends on

- [Linear-constraint loops](../linear-constraint-loops.md)
- [Rational polyhedron](../is-rational-polyhedron.md)
- [Integer points](../integer-points.md)

## Proof depends on

None.

## Sources

- A. M. Ben-Amram, S. Genaim, J. Ouaknine and J. Worrell, *Termination Analysis of Linear-Constraint Programs*, [survey, arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3), §2.2.1, p. 9 (polyhedra), §2.3, pp. 12–14 (executions, termination and constraints), §§2.3.2.1–2.3.2.3, pp. 16–17 (paths, initial sets and affine updates), and §3.3, p. 38 (exclusive paths). The bit representation and the conventions for zero sizes are local.
