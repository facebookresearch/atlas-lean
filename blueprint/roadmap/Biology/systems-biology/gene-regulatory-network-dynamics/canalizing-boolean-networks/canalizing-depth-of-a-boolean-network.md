# Canalizing depth of a Boolean network

This page defines the canalizing depth of a Boolean network, a tuple of Boolean functions that updates a binary state in discrete time. It carries the canalizing depth of single Boolean functions over to the whole network.

A **Boolean network** $(f_1,\dots,f_n)$ is a tuple of Boolean functions $f_i : \{0,1\}^n \to \{0,1\}$ in $n$ variables, with arithmetic over $\mathbb{F}_2$ (product = AND, sum = XOR). A state $x(t) \in \{0,1\}^n$ at time $t$ goes to the state $x(t+1) = (f_1(x(t)),\dots,f_n(x(t)))$ at time $t+1$.

A nonconstant function $f$ is **canalizing in $x_i$** with canalizing value $a \in \{0,1\}$ if $f(x_1,\dots,x_{i-1},a,x_{i+1},\dots,x_n)$ is constant. A function that is canalizing in none of its variables is **noncanalizing**. A function $f$ has **canalizing depth $k$** when $k$ is the number of distinct variables $x_{i_1},\dots,x_{i_k}$ in a nested rule that gives $f = b_1$ when $x_{i_1} = a_1$, else $f = b_2$ when $x_{i_2} = a_2$, and so on up to $x_{i_k}$, and otherwise gives $f = g$. Here the $a_j, b_j$ are bits, and the core $g \not\equiv b_k$ is a noncanalizing function of the remaining variables. Because the core is noncanalizing, every function has a single well-defined depth.

**Definition.** A Boolean network $(f_1,\dots,f_n)$ has canalizing depth $k$ when each $f_i$ has depth $k$.

## Sources

- E. Paul, G. Pogudin, W. Qin, R. Laubenbacher, "The dynamics of canalizing Boolean networks", *Complexity* 2020 (2020) 3687961. Definition 6. <https://doi.org/10.1155/2020/3687961>. PMCID: PMC10399297.
