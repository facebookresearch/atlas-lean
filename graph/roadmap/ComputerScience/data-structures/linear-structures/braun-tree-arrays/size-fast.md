# Size fast

`size_fast t`: the size of a Braun tree, computed in time quadratic
in the height (book §11.5.1). The recursive result on the right subtree
is bound once and reused, so the cost model `Tsize_fast` — which charges
one recursive call — describes this definition.
