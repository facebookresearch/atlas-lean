# Mutual orthogonality of Latin squares

Let $I$ and $X$ be sets. For each $i \in I$, let $L_i:X\times X\to X$ be an array with rows, columns and symbols indexed by $X$. The family consists of **mutually orthogonal Latin squares** if the following conditions hold:

- For every $i\in I$ and $x\in X$, the row $y\mapsto L_i(x,y)$ is a bijection of $X$.
- For every $i\in I$ and $y\in X$, the column $x\mapsto L_i(x,y)$ is a bijection of $X$.
- Whenever $i,j\in I$ are distinct, the map $(x,y)\mapsto (L_i(x,y),L_j(x,y))$ is a bijection of $X^2$.

Neither set need be finite or nonempty. The last condition is vacuous if $I$ has fewer than two elements. When $X$ is empty or a singleton, all three conditions hold for every family.

## Sources

- R. C. Bose, *On the application of the properties of Galois fields to the problem of construction of hyper-Graeco-Latin squares*, Sankhyā 3 (1938). The definition here also allows infinite sets.
