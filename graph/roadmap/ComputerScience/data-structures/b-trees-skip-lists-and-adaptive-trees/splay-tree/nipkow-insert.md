# Nipkow Insert

Insert a key by splaying (Nipkow's `insert`, FDSA §21.1): splay `x` to the root;
if it is there the splayed tree is returned, otherwise `x` becomes the new root with the
splayed tree split around it. This is the book's formulation (splay, then rebuild
around the new root). It computes the same tree as `SplayTree.insert`
(`insert_eq_nipkowInsert`), which applies `split` to the splayed tree instead;
`costInsert` in `CSLibExt.Algorithms.Lean.DataStructures.SplayTree.Amortized`
charges the book's splay-then-rebuild.
