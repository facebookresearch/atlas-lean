# Sanitized information and the Chinese Wall $*$-property

In the [Chinese Wall model](chinese-wall-model.md), fix a company dataset $y_o$ and a conflict of interest class $x_o$.

- (Definition 2) Information in object $o_a$ is *sanitized* when $y_a = y_o$ and *unsanitized* otherwise.
- (Axiom 5) For every object $o_a$, $y_a = y_o$ if and only if $x_a = x_o$.
- (Axiom 6, $*$-property) Start with access matrix $N$ and a request by subject $s_u$ for object $o_b$. Write access is allowed exactly when a transition for that request, whether the request is granted or denied, leads to a matrix $N'$ satisfying two conditions: $N'(u,b)$ is true, and no object $o_a$ with $N'(u,a)$ true has both $y_a \ne y_b$ and $y_a \ne y_o$. Here the readable objects for $s_u$ are the ones with $N'(u,a)$ true.

## Remarks

If $s_u$ may write to $o_b$, then every object $s_u$ can read lies in the company dataset of $o_b$ or is sanitized: see [A Chinese Wall write needs every readable object in the same dataset or sanitized](company-eq-or-sanitized-of-write-permitt.md).

## Sources

- D. F. C. Brewer and M. J. Nash, "The Chinese Wall security policy", *Proceedings of the 1989 IEEE Symposium on Security and Privacy*, pp. 206–214, copy at <https://cgi.cse.unsw.edu.au/~meyden/3441/brewernash.pdf>: Annex A, "Basic model" (Definition 1), p. 212, and "Sanitized information" (Definition 2 and Axioms 5–6), p. 213.
