# He–Macaulay layer decomposition theorem

This page asks how a nonzero Boolean function can be written over $\mathbb{F}_2$ as nested layers of products of literals around a noncanalizing core. It also asks how the sizes of those layers relate to the canalizing depth of the function.

Let $f : \{0,1\}^n \to \{0,1\}$ be a Boolean function, with arithmetic over $\mathbb{F}_2$ (product = AND, sum = XOR). A nonconstant $f$ is **canalizing in $x_i$** with canalizing value $a \in \{0,1\}$ if $f(x_1,\dots,x_{i-1},a,x_{i+1},\dots,x_n)$ is constant. A function that is canalizing in none of its variables is **noncanalizing**. The **canalizing depth** of $f$ is the number $k$ of distinct variables $x_{i_1},\dots,x_{i_k}$ in a nested rule that gives $f = b_1$ when $x_{i_1} = a_1$, else $f = b_2$ when $x_{i_2} = a_2$, and so on up to $x_{i_k}$, and otherwise gives $f = g$. Here the bits are $a_j, b_j$, and the core $g \not\equiv b_k$ is a noncanalizing function of the remaining variables. Because the core is noncanalizing, every function has a single well-defined depth.

**Theorem.** Every Boolean function $f \not\equiv 0$ can be written uniquely as

$$f = M_1\Bigl(M_2\bigl(\cdots\bigl(M_{r-1}(M_r\,p_C + 1) + 1\bigr)\cdots\bigr) + 1\Bigr) + b, \qquad M_i = \prod_{j=1}^{k_i} (x_{i_j} + a_{i_j}),$$

where $r$ is the number of layers, $b$ and the $a_{i_j}$ are bits in $\{0,1\}$, each layer $M_i$ is the product of its $k_i$ literals $x_{i_j} + a_{i_j}$, $p_C \not\equiv 0$ is noncanalizing, each variable occurs in exactly one of $M_1,\dots,M_r,p_C$, and $k = k_1 + \dots + k_r$ is the canalizing depth of $f$. The only restrictions are two exceptional cases: (E1) if $p_C \equiv 1$ and $r \neq 1$ then $k_r \geq 2$; (E2) if $p_C \equiv 1$, $r = 1$ and $k_1 = 1$ then $b = 0$.

## Expansion

Each layer $M_i$ is a product of literals. If any literal in $M_1$ vanishes (some $x_{i_j} = a_{i_j}$), the whole expression collapses to $b$, which is the first canalizing step. If all literals of $M_1$ equal $1$, the value is $M_2(\cdots)+1+b$ and the next layer acts with the complemented output. Variables inside one layer canalize with the same output, so they form an unordered block, while blocks are ordered. The exceptional cases remove the two ambiguities that appear when the core is constant (a last layer of size one can be merged into the constant).

## Sources

- E. Paul, G. Pogudin, W. Qin, R. Laubenbacher, "The dynamics of canalizing Boolean networks", *Complexity* 2020 (2020) 3687961. Theorem 1 (citing He and Macaulay, Theorem 4.5). <https://doi.org/10.1155/2020/3687961>. PMCID: PMC10399297.
