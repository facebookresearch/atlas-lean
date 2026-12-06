# PIH input encoding

Encode the existing CSP representation together with
`(|V| + |E|) * |Σ|` unary padding bits. Repeated allowed label pairs are removed,
preserving each validity function and all constraint multiplicities. On valid inputs,
each relation then has at most `|Σ|²` entries, so the encoded length is bounded above
by a polynomial in the source's size and below by that size. Thus the existing
encoded-length `FPT` notion uses the source's size convention.
