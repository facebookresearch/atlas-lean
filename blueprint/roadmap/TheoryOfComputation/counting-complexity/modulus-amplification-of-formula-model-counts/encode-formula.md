# Encode Formula

The unary `header f.arity` followed by the preorder code `encodeBody f.body`.
The header records all assignment variables, including unused ones. This uncounted form
is used to compare lengths; `framedEncoding` uses the additional frame count.
