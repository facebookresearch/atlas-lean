# Feasible region of the stacked system

The feasible region of a linear program with
constraint matrix $A$ and right-hand side $b$ is the polyhedron in free variables cut out by the
stacked system $\begin{bmatrix} A \\ -I \end{bmatrix} x \le \begin{bmatrix} b \\ 0 \end{bmatrix}$,
whose last rows state $-x_j \le 0$.
