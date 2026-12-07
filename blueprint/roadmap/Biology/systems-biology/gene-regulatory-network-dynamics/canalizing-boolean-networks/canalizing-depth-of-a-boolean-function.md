# Canalizing depth of a Boolean function

This page defines the canalizing depth of a Boolean function. The depth counts how many variables a nested canalizing rule can fix one after another before only a noncanalizing core is left.

Let $f : \{0,1\}^n \to \{0,1\}$ be a Boolean function, with arithmetic over $\mathbb{F}_2$ (product = AND, sum = XOR). A nonconstant $f$ is **canalizing in $x_i$** with canalizing value $a \in \{0,1\}$ if $f(x_1,\dots,x_{i-1},a,x_{i+1},\dots,x_n)$ is constant. A function that is canalizing in none of its variables is **noncanalizing**.

**Definition.** The function $f$ has **canalizing depth $k$** if it can be written as a nested rule

$$f(x) = \begin{cases} b_1, & x_{i_1} = a_1,\\ b_2, & x_{i_1} \neq a_1,\ x_{i_2} = a_2,\\ \ \vdots & \\ b_k, & x_{i_1} \neq a_1,\dots,x_{i_{k-1}} \neq a_{k-1},\ x_{i_k} = a_k,\\ g(x), & x_{i_1} \neq a_1,\dots,x_{i_k} \neq a_k, \end{cases}$$

with distinct indices $i_1,\dots,i_k \in \{1,\dots,n\}$, bits $a_j, b_j \in \{0,1\}$, $g \not\equiv b_k$, and the **core** $g$ a noncanalizing function of the remaining variables. Because the core is required to be noncanalizing, every function has a single well-defined depth: noncanalizing functions have depth $0$, and **nested canalizing** functions have the maximal depth $n$ (constant core).

## Sources

- E. Paul, G. Pogudin, W. Qin, R. Laubenbacher, "The dynamics of canalizing Boolean networks", *Complexity* 2020 (2020) 3687961. Definition 4, Remark 1, Definition 5. <https://doi.org/10.1155/2020/3687961>. PMCID: PMC10399297.
