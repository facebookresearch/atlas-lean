# Register assignments as state updates

Let $I$ be a set of register names and $V$ a nonempty set of values. A state $s : I \to V$ gives the current contents of each register.

A register assignment $b$ has a destination $x \in I$ and a right-hand side whose free register names form the read set $D(b) \subseteq I$. Its write set is $R(b) = \{x\}$. Write the computation as a total function $F_b : (D(b) \to V) \to V$. The assignment acts on states by

$$
T_b(s)(i) =
\begin{cases}
F_b(s|_{D(b)}) & \text{if } i=x, \\
s(i) & \text{if } i\ne x.
\end{cases}
$$

Here $s|_{D(b)}$ is the restriction of the incoming state to the operands. In particular, a destination used as an operand contributes its old value. A constant assignment takes the empty input tuple. The instruction has no effect outside its destination.

## Depends on

- [Register conflicts and data hazards](register-conflicts-and-data-hazards.md)

## Proof depends on

None.

## Sources

- S. Foster, F. Zeyda and J. Woodcock, [*Unifying heterogeneous state-spaces with lenses*](https://www-users.cs.york.ac.uk/~simonf/simon-foster/assets/pdf/ICTAC2017.pdf), ICTAC 2016, authors' version, printed p. 3, Tables 1 and 2 (assignment and free variables), p. 6, Definition 1 (function lookup and update), p. 10, Definitions 8 and 9 (expressions, constants and operands), and p. 14, Definition 14 (assignment). Here the variables are registers and the expression's arguments are indexed by its free registers. [Published edition](https://doi.org/10.1007/978-3-319-46750-4_17) (not read; unverified).
