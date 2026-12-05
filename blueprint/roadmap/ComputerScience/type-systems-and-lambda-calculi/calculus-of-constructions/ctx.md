# Contexts of pure type systems

A context of length $n + 1$ is a context $\Gamma$ of length
$n$ followed by a declaration of a new variable whose type is a pseudo-term in scope $n$, so that
it may mention the variables of $\Gamma$; the new variable is the index $0$. Barendregt's
pseudo-contexts are finite sequences of declarations with distinct subjects (*Lambda calculi with
types*, Definition 5.1.10(3)); only those whose types mention earlier variables alone can be
written here, and by Lemma 5.2.8 these include every legal context.
