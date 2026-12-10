# Message

For a variable $v$ and a list $B$ of factors, the message of $B$ for $v$ is the
factor whose scope is the union of the scopes of the factors of $B$ without $v$, and whose value at
an assignment $x$ is the sum, over the values $a$ of $v$, of the product of the values of the
factors of $B$ at $x$ with $v$ set to $a$.
