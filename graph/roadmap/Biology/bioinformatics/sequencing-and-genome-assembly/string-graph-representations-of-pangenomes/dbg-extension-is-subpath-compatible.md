# The de Bruijn labelling extension is subpath compatible

If `G` is a de Bruijn graph of
length `k` (`G.IsDeBruijn k`), then `dbgExtension G k` is subpath compatible on the paths of `G`
(`(dbgExtension G k).IsSubpathCompatible G`).
