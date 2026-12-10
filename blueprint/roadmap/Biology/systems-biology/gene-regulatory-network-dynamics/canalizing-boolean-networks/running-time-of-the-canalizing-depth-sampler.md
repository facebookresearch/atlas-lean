# Running time of the canalizing depth sampler

This page asks how much time the rejection sampler for Boolean functions of a fixed canalizing depth takes to return a function, compared with the size of the function it returns.

Let $f : \{0,1\}^n \to \{0,1\}$ be a Boolean function, with arithmetic over $\mathbb{F}_2$ (product = AND, sum = XOR). A nonconstant $f$ is **canalizing in $x_i$** with canalizing value $a \in \{0,1\}$ if $f(x_1,\dots,x_{i-1},a,x_{i+1},\dots,x_n)$ is constant. A function that is canalizing in none of its variables is **noncanalizing**. The **canalizing depth** $k$ of $f$ is the number of distinct variables that a nested canalizing rule tests one after another (each test $x_{i_j} = a_j$ fixing the output to a bit $b_j$) before a noncanalizing core of the remaining variables is left.

By the He–Macaulay theorem, every $f \not\equiv 0$ can be written uniquely as

$$f = M_1\Bigl(M_2\bigl(\cdots\bigl(M_{r-1}(M_r\,p_C + 1) + 1\bigr)\cdots\bigr) + 1\Bigr) + b, \qquad M_i = \prod_{j=1}^{k_i} (x_{i_j} + a_{i_j}),$$

where $b$ and the $a_{i_j}$ are bits, $p_C \not\equiv 0$ is a noncanalizing core, each variable occurs in exactly one of $M_1,\dots,M_r,p_C$, and $k = k_1 + \dots + k_r$ is the canalizing depth of $f$. The only restrictions are two exceptional cases: (E1) if $p_C \equiv 1$ and $r \neq 1$ then $k_r \geq 2$; (E2) if $p_C \equiv 1$, $r = 1$ and $k_1 = 1$ then $b = 0$.

The **sampler** takes $n$ and $k$ with $0 \le k \le n$. It draws the bits $b, a_1,\dots,a_n$, a random $k$-subset of variables, a uniformly random ordered partition of it into layers $X_1 \sqcup \dots \sqcup X_r$ (nonempty disjoint subsets in a given order), and a random noncanalizing core $p_C$ on the other variables. It forms $f$ by the decomposition above, with $M_i$ the product of the literals of the variables in $X_i$, and it discards and draws again any output that violates (E1)–(E2). The output is the truth table of $f$, which has $2^n$ entries, so the output has size $2^n$. The time counts all draws and reruns, on average over the random choices, and $O(n\,2^n)$ means at most a constant times $n\,2^n$ steps.

**Proposition.** Let the sampler above run, with its reruns, until it returns a function of depth $k$ in $n$ variables; this takes $O(n\,2^n)$ time, nearly optimal for an output of size $2^n$.

## Expansion

Noncanalizing cores are found by rejection, which is fast because canalizing functions are a vanishing fraction of all Boolean functions.

## Sources

- E. Paul, G. Pogudin, W. Qin, R. Laubenbacher, "The dynamics of canalizing Boolean networks", *Complexity* 2020 (2020) 3687961. Remark 2, Proposition B.2. <https://doi.org/10.1155/2020/3687961>. PMCID: PMC10399297.
