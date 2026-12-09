# At most one company dataset per conflict class

**Theorem 2.** In the [Chinese Wall model](chinese-wall-model.md), with labels such that objects of the same company dataset belong to the same conflict of interest class (Axiom 1), let $N$ be an access matrix reachable from the all-false initial matrix of Axiom 3 along the transitions of the model. A transition grants a request $R(v, r)$ exactly when the simple-security rule (Axiom 2) allows it, as it always does for a subject with no recorded access (Axiom 4); a grant sets only $N(v, r)$ to true, and a denial leaves the matrix unchanged. If $N(u, a)$ and $N(u, b)$ are true and $x_a = x_b$, then $y_a = y_b$. So in every such matrix, each subject has accessed objects of at most one company dataset in each conflict of interest class.

A subject needs no access initially (Axiom 3); its first request succeeds (Axiom 4), and by induction on the
granted requests, [Theorem 1](chinese-wall-access-stays-in-one-dataset-per-class.md) lets each later grant in a class only within the dataset of the first access there.

## Sources

- D. F. C. Brewer and M. J. Nash, "The Chinese Wall security policy", *Proceedings of the 1989 IEEE Symposium on Security and Privacy*, pp. 206–214, copy at <https://cgi.cse.unsw.edu.au/~meyden/3441/brewernash.pdf>: Annex A, Theorem 2 and its proof, p. 212.
