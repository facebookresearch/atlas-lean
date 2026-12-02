# Maximum Satisfying Linear Subsystem Feasible

An instance consists of the number $n$ of variables, a list of $m$ equations, each a pair
$(a_i, b_i)$ of a list $a_i$ of integers (the $i$-th row of the integer $m \times n$ matrix $A$)
and an integer $b_i$ (the $i$-th entry of the integer $m$-vector $b$), listed with repetition, and
a natural number $K$. Some rational vector $x \in \mathbb{Q}^n$ satisfies at least $K$ of the $m$ equations
$a_i \cdot x = b_i$, counted with repetition, where $a_i \cdot x = \sum_{j < n} a_{i,j} x_j$, an entry missing from $a_i$
counting as $0$ and entries past the $n$-th ignored.
