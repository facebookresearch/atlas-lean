# Admissible conjunctive queries over a schema

A query `Q` is admissible over `S` when its
body has at least one atom, every head term is a variable (a variable may repeat), every head
term occurs in some body atom, and every body atom names a relation of `S` and has its arity.
Constants may occur in body atoms; a Boolean query has the empty head.
