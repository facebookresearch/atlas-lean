# Sanitized information and the Chinese Wall $*$-property

In the [Chinese Wall model](chinese-wall-model.md), whose labels satisfy Axiom 1 (objects of the same company dataset belong to the same conflict of interest class), fix a company dataset $y_o$ and a conflict of interest class $x_o$.

- (Definition 2) An object $o_a$ contains *sanitized* information if $y_a = y_o$ and *unsanitized* information if $y_a \ne y_o$.
- (Axiom 5) An object bears the label $y_o$ if and only if it bears the label $x_o$.
- (Axiom 6, $*$-property) Write access to an object $o_b$ by a subject $s_u$ in the history $N$ is permitted if and only if some transition of the model for the request $R(u, b)$, granted or not, leads from $N$ to a history $N'$ in which $N'(u, b)$ is true and there is no object $o_a$ with $N'(u, a)$ true such that $y_a \ne y_b$ and $y_a \ne y_o$. As in the source, the objects that $s_u$ can read are the $o_a$ with $N'(u, a)$ true.

## Remarks

A subject may write to an object only if every object it can read is either in the same company dataset or contains sanitized information ([A Chinese Wall write needs every readable object in the same dataset or sanitized](company-eq-or-sanitized-of-write-permitt.md)).

## Sources

- D. F. C. Brewer and M. J. Nash, "The Chinese Wall security policy", *Proceedings of the 1989 IEEE Symposium on Security and Privacy*, pp. 206–214, copy at <https://cgi.cse.unsw.edu.au/~meyden/3441/brewernash.pdf>: Annex A, "Sanitized information" (Definition 2 and Axioms 5–6), p. 213.
