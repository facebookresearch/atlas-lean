# While and inflationary while query languages

Fix a finite database schema $\mathbf{R}$. A *`while` program* over $\mathbf{R}$ uses a finite collection of relational variables of specified sorts (or arities), including the input relation names of $\mathbf{R}$, auxiliary relational variables initialized to the empty relation, and a designated output variable. It is a finite sequence of *assignment statements* of the form `T := E`, where `T` is a relational variable and `E` is a relational-algebra expression of the same sort (or arity) over the program's relational variables, and *loop statements* of the form `while change do begin <body> end`, where `<body>` is a finite sequence of assignment and loop statements; nesting of loops is permitted.

Under *noninflationary semantics*, executing `T := E` evaluates `E` on the current database state and overwrites the value of `T` with the result. Executing `while change do begin <body> end` repeatedly executes `<body>` as long as an execution changes the value of at least one relational variable, halting once a pass produces no change. Given a finite input instance $I$ over $\mathbf{R}$, the output $P(I)$ of a `while` program $P$ is the final value of the designated output variable if $P$ terminates on $I$, and is undefined otherwise. A *`while` query* is a partial mapping from finite instances over $\mathbf{R}$ to finite relations over the output sort defined by some `while` program.

An *inflationary while* (`while+`) program has the same syntax except that each assignment statement is written `T += E` and is evaluated *cumulatively*, updating the value of `T` to the union of its previous value and the result of evaluating `E`. A *`while+` query* is a query defined by some `while+` program. A `while` or `while+` program is *constant-free* if none of its relational-algebra expressions contains constants, and is *Boolean* if its designated output variable has arity $0$ (returning $\{\langle\rangle\}$ for $\mathrm{true}$ and $\emptyset$ for $\mathrm{false}$ when it terminates).

## Depends on

- [Relational algebra queries](../relational-algebra/expr.md)
- [Relational algebra queries with constants](../relational-algebra/const-expr.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 14.1, pp. 344-347 (noninflationary `while` and inflationary `while+` languages); Section 3.3, p. 32 ($0$-ary Boolean relations).
