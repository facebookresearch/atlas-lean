# Subst

Capture-avoiding simultaneous substitution in a type: each free index $n$ becomes the type
$\sigma(n)$, and under the binders of $\forall X{:}K.\,A$ and $\lambda X{:}K.\,A$ the body $A$ is
substituted by the lift of $\sigma$, which keeps index $0$ and sends $n + 1$ to $\sigma(n)$
weakened by one binding.
