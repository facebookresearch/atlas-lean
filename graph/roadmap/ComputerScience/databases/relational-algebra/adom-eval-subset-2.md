# Constants are the only new values

`adom(q(db)) ⊆ adom(db) ∪ consts(q)`, for every
database `db`, conforming or not. Both the relation-name type and the attribute type are
finite, and attribute and value equality are decidable. The source's bound also allows the
constants of the query; here they contribute exactly `consts(q)`, the values of the constant
singletons occurring in the query.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, Section 4.2, p. 41, where adom(q(I)) ⊆ adom(q) ∪ adom(I) is stated for rule-based conjunctive queries.
