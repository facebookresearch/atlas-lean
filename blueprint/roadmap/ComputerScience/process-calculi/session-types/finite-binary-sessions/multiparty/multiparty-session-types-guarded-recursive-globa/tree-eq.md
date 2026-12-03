# Tree Eq

Strong bisimilarity of the observation system `obsLTS` on recursive types. On
closed, guarded, label-valid types this is equality of the regular trees they denote, with
choices compared as label-indexed families (`treeEq_iff_head`). On other terms it is only
this observation relation: a repeated label is observed at its first entry, and free
variables and unguarded binders such as `mu t. t` have no observations, so they are all
related to each other. It is not equality of presentations and not agreement on a bounded
prefix.
