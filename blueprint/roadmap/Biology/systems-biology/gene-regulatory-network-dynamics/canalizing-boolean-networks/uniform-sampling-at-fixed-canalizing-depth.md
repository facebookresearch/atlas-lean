# Uniform sampling at fixed canalizing depth

This page asks how to draw a Boolean function in $n$ variables uniformly at random among all functions of a given canalizing depth $k$, by drawing the parts of its layer decomposition at random.

Let $f : \{0,1\}^n \to \{0,1\}$ be a Boolean function, with arithmetic over $\mathbb{F}_2$ (product = AND, sum = XOR). A nonconstant $f$ is **canalizing in $x_i$** with canalizing value $a \in \{0,1\}$ if $f(x_1,\dots,x_{i-1},a,x_{i+1},\dots,x_n)$ is constant. A function that is canalizing in none of its variables is **noncanalizing**. The **canalizing depth** $k$ of $f$ is the number of distinct variables that a nested canalizing rule tests one after another (each test $x_{i_j} = a_j$ fixing the output to a bit $b_j$) before a noncanalizing core of the remaining variables is left.

By the He–Macaulay theorem, every $f \not\equiv 0$ can be written uniquely as

$$f = M_1\Bigl(M_2\bigl(\cdots\bigl(M_{r-1}(M_r\,p_C + 1) + 1\bigr)\cdots\bigr) + 1\Bigr) + b, \qquad M_i = \prod_{j=1}^{k_i} (x_{i_j} + a_{i_j}),$$

where $b$ and the $a_{i_j}$ are bits, $p_C \not\equiv 0$ is a noncanalizing core, each variable occurs in exactly one of $M_1,\dots,M_r,p_C$, and $k = k_1 + \dots + k_r$ is the canalizing depth of $f$. The only restrictions are two exceptional cases: (E1) if $p_C \equiv 1$ and $r \neq 1$ then $k_r \geq 2$; (E2) if $p_C \equiv 1$, $r = 1$ and $k_1 = 1$ then $b = 0$.

In the sampler, $a_i$ is the bit of the literal $x_i + a_i$ of the variable $x_i$ when $x_i$ lies in a layer, and $b$ is the constant added at the end. A **random $k$-subset of variables** is a set of $k$ of the $n$ variables drawn at random. An **ordered partition** of a set into layers $X_1 \sqcup \dots \sqcup X_r$ is a sequence of nonempty disjoint subsets whose union is the set, where the order of the subsets matters. The drawn data form $f$ by the decomposition above: $M_i$ is the product of the literals of the variables in $X_i$, and the core $p_C$ is a function of the variables outside the $k$-subset. To reject an output is to discard it and draw again.

**Proposition.** A uniformly random function of fixed depth $k$ in $n$ variables can be sampled by drawing the bits $b, a_1,\dots,a_n$, a random $k$-subset of variables, a uniformly random ordered partition of it into layers $X_1 \sqcup \dots \sqcup X_r$, and a random noncanalizing core on the other variables, then rejecting outputs that violate (E1)–(E2).

## Expansion

Variables inside one layer canalize with the same output, so they form an unordered block, while blocks are ordered. This is why sampling needs a uniform *ordered* set partition, counted by the Fubini recurrence $p_j = \sum_{i=0}^{j-1} \binom{j}{i} p_{i}$, $p_0 = 1$ (choose the $j - i \ge 1$ elements of the first block; the source's Algorithm 3 prints $p_{j-i}$, which puts $p_j$ itself on the right at $i = 0$). Uniqueness of the decomposition makes the sampler uniform.

## Sources

- E. Paul, G. Pogudin, W. Qin, R. Laubenbacher, "The dynamics of canalizing Boolean networks", *Complexity* 2020 (2020) 3687961. Section 5: Algorithm 2 (correctness from Theorem 1, citing He and Macaulay, Theorem 4.5), Algorithm 3, Remark 3. <https://doi.org/10.1155/2020/3687961>. PMCID: PMC10399297.
