# Bottleneck Path Counted

Select a cutoff by lower-median deletion and contraction, then recover the vertex path
in the original graph at the cutoff. Completeness requires in-range endpoints, distinct source
and target, and distinct edge keys. Use `bottleneckPathLinear` for ties and coincident endpoints.
Charge the median selector's comparisons and one
weight comparison per entry in each filter pass. Vertex indexing and traversal do not
charge weight comparisons. A recursive round is entered only when its edge count satisfies
the two-thirds shrink inequality.
