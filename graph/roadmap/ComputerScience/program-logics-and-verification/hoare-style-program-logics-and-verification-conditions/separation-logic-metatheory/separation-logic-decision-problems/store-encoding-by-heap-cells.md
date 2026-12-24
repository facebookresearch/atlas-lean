# Encoding a store by reserved heap cells

Let $V$ be a countably infinite set of program variables and let $X\subseteq Y\subseteq V$ be finite, possibly empty. For $i\in\{1,2\}$, let $L_i$ be a countably infinite set of locations, $s_i:V\to L_i$ a store, and $h_i:L_i\rightharpoonup L_i$ a partial function with finite domain. The state $(L_2,s_2,h_2)$ encodes $(L_1,s_1,h_1)$ with respect to $X$ and $Y$ exactly when all three conditions hold:

1. $L_1=L_2\setminus\{s_2(y):y\in Y\}$.
2. The restriction of $s_2$ to $Y$ is injective.
3. Viewed as a graph of ordered pairs over $L_2$, $h_2$ is the union of the graph of $h_1$ and $\{(s_2(x),s_1(x)):x\in X\}$.

The two graphs in the union have disjoint domains: the first uses addresses in $L_1$, and the second uses addresses removed from $L_2$ in the first condition.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphane Demri, Étienne Lozes and Alessio Mansutti, "The Effects of Adding Reachability Predicates in Quantifier-Free Separation Logic", ACM Transactions on Computational Logic 22(2) (2021), doi:10.1145/3448269, arXiv:1810.05410v2, Section 3.2, Definition 3.4.
