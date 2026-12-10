# Union-find structure

A union-find structure on e-class ids in `I` stores an
equivalence relation `≡_id` on the ids together with a function `find` such that
`find a = find b` if and only if `a ≡_id b`, and, as in the source, where `find` canonicalizes
ids, `find a ≡_id a`: `find` returns a representative of the equivalence class of its input.
Together these conditions give `find (find a) = find a`, so `find a` is a canonical id.
