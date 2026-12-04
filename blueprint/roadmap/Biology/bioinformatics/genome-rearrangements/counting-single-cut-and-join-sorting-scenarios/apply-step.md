# Apply Step

Applying one single cut-and-join step to a genome: the resulting genome when the step is
legal, and `none` otherwise. Cuts and joins are legal only with `p < q`, so each unordered
operation has exactly one representative; the parameters of a legal cut-join are determined by
the two genomes it joins.
