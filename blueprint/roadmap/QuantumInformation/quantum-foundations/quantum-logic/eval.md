# Meaningful substitution

For a partial Boolean structure $P$ on $A$, an assignment
$\alpha$ of elements of $A$ to the variables and a propositional formula $\varphi$,
`P.eval α φ` is `some` $\varphi^A(\alpha)$ when $\alpha$ lies in the meaningful domain
$D_\varphi$ and `none` otherwise. By recursion on $\varphi$: $\top$ and $p_i$ are defined
everywhere, with values $1_A$ and $\alpha(p_i)$; $\neg\psi$ has the domain of $\psi$ and value
$\neg_A \psi^A(\alpha)$; and $\psi_1 \bowtie \psi_2$, for $\bowtie \in \{\vee, \wedge\}$, is
defined at $\alpha$ exactly when both $\psi_1$ and $\psi_2$ are and
$\psi_1^A(\alpha) \odot_A \psi_2^A(\alpha)$, with value
$\psi_1^A(\alpha) \bowtie_A \psi_2^A(\alpha)$.
