# Rename

Rename the free variables of a type by a renaming $\rho : \mathbb{N} \to \mathbb{N}$: each
free index $n$ becomes $\rho(n)$, and under the binders of $\forall X{:}K.\,A$ and
$\lambda X{:}K.\,A$ the body $A$ is renamed by the lift of $\rho$, which sends $0$ to $0$ and
$n + 1$ to $\rho(n) + 1$.
