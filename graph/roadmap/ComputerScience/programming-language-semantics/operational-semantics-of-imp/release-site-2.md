# Release sites in Boolean expressions

`BExp.ReleaseSite b e` specifies an occurrence in
`b` of the arithmetic expression in `e = .inl a` or the Boolean expression in `e = .inr b'`.
A site can be the root, be in the arithmetic arguments of a comparison, or descend through
negation or conjunction.
