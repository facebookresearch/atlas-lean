# Program

A Datalog program: a finite list of rules, as raw syntax (see `Rule`). No schema is
recorded: the relations of a program are not declared, so the empty program has no head
relation and `Program.T []` keeps every fact.
