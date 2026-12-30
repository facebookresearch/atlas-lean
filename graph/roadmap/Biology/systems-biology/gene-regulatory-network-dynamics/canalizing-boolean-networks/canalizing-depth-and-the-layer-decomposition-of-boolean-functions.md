# Canalizing depth and the layer decomposition of Boolean functions

Let $f : \{0,1\}^n \to \{0,1\}$ be a Boolean function, with arithmetic over $\mathbb{F}_2$ (product = AND, sum = XOR). A nonconstant $f$ is **canalizing in $x_i$** with canalizing value $a \in \{0,1\}$ if $f(x_1,\dots,x_{i-1},a,x_{i+1},\dots,x_n)$ is constant. The function $f$ has **canalizing depth $k$** if it can be written as a nested rule

$$f(x) = \begin{cases} b_1, & x_{i_1} = a_1,\\ b_2, & x_{i_1} \neq a_1,\ x_{i_2} = a_2,\\ \ \vdots & \\ b_k, & x_{i_1} \neq a_1,\dots,x_{i_{k-1}} \neq a_{k-1},\ x_{i_k} = a_k,\\ g(x), & x_{i_1} \neq a_1,\dots,x_{i_k} \neq a_k, \end{cases}$$

with distinct indices $i_1,\dots,i_k$, bits $a_j, b_j$, $g \not\equiv b_k$ when $k>0$, and the **core** $g$ a noncanalizing function of the remaining variables. For $k=0$ there are no tests and $f=g$. Every function has a single well-defined depth: noncanalizing functions have depth $0$, and **nested canalizing** functions have the maximal depth $n$ (constant core). A Boolean network $(f_1,\dots,f_n)$ has canalizing depth $k$ when each $f_i$ has depth $k$.

**Layer decomposition (He–Macaulay).** Every Boolean function $f \not\equiv 0$ can be written uniquely as

$$f = M_1\Bigl(M_2\bigl(\cdots\bigl(M_{r-1}(M_r\,p_C + 1) + 1\bigr)\cdots\bigr) + 1\Bigr) + b, \qquad M_i = \prod_{j\in X_i} (x_j + a_j),$$

where $p_C \not\equiv 0$ is noncanalizing. The layers $X_1,\dots,X_r$ are ordered, nonempty, pairwise disjoint sets of variables of sizes $k_1,\dots,k_r$; their internal order does not matter. All other variables are inputs to $p_C$, possibly inessential. The depth is $k = k_1 + \dots + k_r$. For $r=0$ the expression means $p_C$ alone, with no outer bit. For $r=1$ it means $M_1 p_C + b$. There are two exceptions:

- (E1) If $p_C \equiv 1$ and $r > 1$, then $k_r \geq 2$.
- (E2) If $p_C \equiv 1$, $r = 1$ and $k_1 = 1$, then $b = 0$.

**Uniform sampling.** For $0 \leq k \leq n$, draw the bits $b,a_1,\dots,a_n$, a $k$-subset of the variables, an ordered partition of that subset and a core truth table on its complement, all uniformly. Reject a canalizing core, a zero core when $k>0$, or a violation of (E1) or (E2). Each function of depth $k$ occurs equally often and with positive probability among accepted proposals, and no other function occurs.

The positive-depth procedure is credited to Paul, Pogudin, Qin and Laubenbacher. The case $k=0$ is an extension here: the sampler returns the core without an outer bit and allows the zero core, so the zero function is among the outputs. Algorithm 2, step 1(d), always requires a nonzero core; the source neither states nor proves this extended sampling claim (not read; unverified).

The expected time to produce the $2^n$ output bits is $O(n\,2^n)$ uniformly in $k$. The cost convention here counts instructions on a unit-cost natural-number random-access machine and fair bit draws. Two fixed programs compute the seed length from $n,k$ and process a seed of that many bits, respectively. Each proposal has one seed; spare seeds are rejected. The trial records the proposal and the acceptance decision and writes the output truth table on success. Independent trials repeat until success.

## Sources

- E. Paul, G. Pogudin, W. Qin, R. Laubenbacher, "The dynamics of canalizing Boolean networks", *Complexity* 2020 (2020) 3687961. Definitions 3–6, Theorem 1 (citing He and Macaulay, Theorem 4.5), Algorithms 2–3, Remarks 2–3. <https://doi.org/10.1155/2020/3687961>. PMCID: PMC10399297.
