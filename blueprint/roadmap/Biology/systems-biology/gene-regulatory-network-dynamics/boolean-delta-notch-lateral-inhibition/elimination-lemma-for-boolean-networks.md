# Elimination lemma for Boolean networks

This page is about a Boolean network from which one variable that does not regulate itself is removed. It asks how the fixed points and the asynchronous paths of the reduced network relate to those of the full network.

Let $\mathbb B=\{0,1\}$. A Boolean network on $n$ variables is a map $f:\mathbb B^n\to\mathbb B^n$. A state $x$ is a fixed point of $f$ when $f(x)=x$. The asynchronous graph of $f$ updates one component at a time. Its vertex set is $\mathbb B^n$, and it has an edge from $x$ to $y\neq x$ when $y$ differs from $x$ only in one component $i$ and $y_i=f_i(x)$.

The interaction graph of $f$ is the signed multidigraph on $\{1,\dots,n\}$ with an edge from $j$ to $i$ when $f_i$ depends on $x_j$. That is, changing only the $j$-th component of some state changes the value of $f_i$. A loop at $n$ is an edge from $n$ to itself. So "no loop at $n$" means that $f_n$ does not depend on $x_n$.

For $x\in\mathbb B^{n-1}$ and $a\in\mathbb B$, $(x,a)\in\mathbb B^n$ is the state whose first $n-1$ components are $x$ and whose last component is $a$. The reduced map $\tilde f:\mathbb B^{n-1}\to\mathbb B^{n-1}$ has the components $\tilde f_i$, $i=1,\dots,n-1$, defined below.

**Lemma.** For $f:\mathbb B^n\to\mathbb B^n$ whose interaction graph has no loop at $n$, set $\tilde f_i(x)=f_i(x,f_n(x,0))$. Then $x$ is a fixed point of $\tilde f$ if and only if $(x,f_n(x,0))$ is a fixed point of $f$, and a path from $x$ to $y$ in the asynchronous graph of $\tilde f$ lifts to a path from $(x,f_n(x,0))$ to $(y,f_n(y,0))$ for $f$.

## Sources

- E. Tonello and H. Siebert, "Boolean analysis of lateral inhibition", Journal of Mathematical Biology 81(2) (2020) 463–486, <https://doi.org/10.1007/s00285-020-01515-9>, PMCID PMC7427764. Section 2, Theorem 2.1.
