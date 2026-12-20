# While programs with destructive and cumulative assignment

Let $\mathbf R$ be a database schema. A *while program* over $\mathbf R$ uses a finite set of relational variables of specified sorts, among them the relation names of $\mathbf R$, and is a finite sequence of statements of two kinds:

- an *assignment* of a relational algebra expression $E$ to a relational variable $R$ of the same sort as the result of $E$;
- a *loop* `while change do begin` $P$ `end`, whose body $P$ is again a while program, so that loops may be nested.

Relational variables that are not in $\mathbf R$ are initialized to the empty relation, and one designated variable holds the output. A loop executes its body repeatedly as long as an execution of the body changes some relation, that is, until a stable state is reached.

- In the *noninflationary* language $\mathrm{while}$, an assignment $R := E$ is destructive: the value of $R$ becomes the result of evaluating $E$ on the current values of the variables.
- In the *inflationary* language $\mathrm{while}^+$, an assignment, written $R \mathrel{+}= E$, is cumulative: it adds the result of $E$ to the old value of $R$, so that no tuple is ever removed from a relation.

The *image* $P(I)$ of a program $P$ on an instance $I$ over $\mathbf R$ is the value finally assigned to the output variable if $P$ terminates on $I$; otherwise $P(I)$ is undefined. The queries expressible in $\mathrm{while}$ are the *while queries*.

## Depends on

- [Relational algebra queries](../../relational-algebra/expr.md)

## Proof depends on

None.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, the introduction to Chapter 14, p. 342 (the noninflationary languages define "the while queries"); Section 14.1, pp. 344–346; Section 14.4, p. 367 ("The set of queries expressible in while, $\mathrm{CALC}{+}\mu$, and $\mathrm{datalog}^{\neg\neg}$ is called the while queries").
