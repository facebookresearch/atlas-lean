# Queries create no values

For every database `db` (conforming or not) and every query
`e`, every value in the result already occurs in `db`. Both the relation-name type and the
attribute type are finite, and attribute and value equality are decidable; each individual
relation being a finite set would not by itself bound the values across infinitely many names
or attributes. The source's bound also allows the
constants of the query; here they contribute nothing, because constants occur only in selection
conditions, which filter tuples, and no constructor of `Expr` builds a tuple from a constant.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, Section 4.2, p. 41, where adom(q(I)) ⊆ adom(q) ∪ adom(I) is stated for rule-based conjunctive queries.
