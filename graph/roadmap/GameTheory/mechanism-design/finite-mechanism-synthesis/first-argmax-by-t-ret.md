# First Argmax By T ret

If the counted comparison decides `<` on the keys of all elements satisfying `P`, and every
entry of the row satisfies `P`, the costed scan returns the same outcome as `firstArgmax` on the
keys (same tie rule). A comparator that is correct on `P` can be wrong on an entry outside `P`,
so the hypothesis on every entry is needed.
