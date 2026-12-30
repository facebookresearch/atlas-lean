# Moret-Bailly's operator $\mathcal{D}_n$

For a commutative monoid $A$, a commutative
group $B$, a map $f \colon A \to B$ and $x = (x_1, \dots, x_n) \in A^n$,

$$\mathcal{D}_n(f)(x) = \sum_{\emptyset \ne I \subseteq \{1, \dots, n\}}
(-1)^{n + \# I} f\Bigl(\sum_{i \in I} x_i\Bigr).$$

The empty set is left out of the sum, so `crossEffect 0 f = 0`; for $f(0) = 0$ this is the sum
over all $I$ (`crossEffect_eq_sum_sub`). Moret-Bailly's definition, for a commutative group $A$,
is the special case of a group $A$.
