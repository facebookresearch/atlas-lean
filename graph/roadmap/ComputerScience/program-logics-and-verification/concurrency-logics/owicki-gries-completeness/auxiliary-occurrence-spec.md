# Occurrence characterization of auxiliary variables

A set `A` of simple variables is
a set of auxiliary variables of `S` exactly when every occurrence in `S` of a variable of
`A` lies in an assignment whose left-hand side belongs to `A`: `skip` is vacuous, an
assignment to a member of `A` imposes no restriction on its right-hand side, every other
assignment's right-hand side and every conditional, loop and `await` guard is free of `A`,
and the criterion holds jointly for both sides of sequencing and parallel composition and
for every branch and body. This pins the reused `Program.Auxiliary` to the page's
definition; its guard and right-hand-side clauses are the definition's "in particular"
consequences.
