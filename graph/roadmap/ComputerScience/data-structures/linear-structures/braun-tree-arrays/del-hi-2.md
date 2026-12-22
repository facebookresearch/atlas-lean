# Del hi

`del_hi n t`: follow the supplied index `n` and replace the reached
subtree by `Leaf` when the remaining index is 1; a `Leaf` reached
earlier stays `Leaf`. Deleting the last list element requires a Braun
tree and `n = numNodes t` (book §11.4, `del_hi`).
