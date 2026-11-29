# Oriented angle of two vectors

Let $V$ be a two-dimensional real inner product space with a chosen orientation $o$. Write $\omega_o$ for its oriented area form, normalised to take the value $1$ on a positive orthonormal basis. For $u,v\in V$, their oriented angle from $u$ to $v$ is the class modulo $2\pi$ of the principal argument of

$$\langle u,v\rangle+i\,\omega_o(u,v).$$

If either input vanishes the result is the zero class. For nonzero vectors the order matters: the imaginary part distinguishes a turn to the left from a turn to the right.

## Sources

- [Mathlib, `Geometry.Euclidean.Angle.Oriented.Basic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Basic.lean#L45-L77).
