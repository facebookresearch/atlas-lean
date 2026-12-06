# Population

Living cells, represented by their lineage depth and mutational burden. List positions
identify distinct cells even when their depths and burdens agree. The progenitor has both
counts zero. At division `i`, the selected mother is removed and two daughters are appended;
each inherits her burden and adds its own new mutations. Infinite sites makes this addition
exact: new mutations are distinct from all previous mutations and from one another.
