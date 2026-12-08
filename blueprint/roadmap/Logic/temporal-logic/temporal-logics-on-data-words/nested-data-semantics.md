# Nested Data Semantics

An interpretation of the two mutually recursive ND-LTL grammars, including tuple
matching, class positions, both directional fragments, models and satisfiability.
The word and formula types are those of `Cslib.LTL.NestedData`: nonempty finite or infinite
words with letters `Set AP × (Attr → Data)`, and position/class formulas with precisely the
constructors of Decker, Habermehl, Leucker and Thoma, *Ordered Navigation on Multi-attributed
Data Words*, CONCUR 2014, §§2, 3 and 5, https://arxiv.org/abs/1404.6064v1.
