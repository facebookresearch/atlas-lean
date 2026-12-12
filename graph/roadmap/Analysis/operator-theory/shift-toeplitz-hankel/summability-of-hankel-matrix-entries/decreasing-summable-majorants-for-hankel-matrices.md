# A decreasing summable majorant gives a Hilbert–Schmidt Hankel operator

Use indices $i,j,n=0,1,2,\ldots$. Let $k_n$ be complex numbers and suppose $|k_n|\le c_n$ for a nonnegative nonincreasing sequence with $C=\sum_{n\ge0}c_n<\infty$. Then the Hankel matrix $K_{ij}=k_{i+j}$ defines a Hilbert–Schmidt operator $K$ on $\ell^2$, and its Hilbert–Schmidt norm satisfies $\|K\|_{\mathrm{HS}}\le C$.

## Depends on

- [Hilbert–Schmidt matrix](../../compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md): for a complex matrix on the standard sequence basis the relevant quantity is the sum of the squared moduli of all its entries.

## Proof depends on

- [Anti-diagonal slice of a sequence](../hankel-operators/hankel-slice-fun.md): the index-$n$ anti-diagonal runs from $(0,n)$ to $(n,0)$ and has exactly $n+1$ entries. Grouping the nonnegative terms gives $\sum_{i,j}|k_{i+j}|^2=\sum_n(n+1)|k_n|^2$. For each $n$, monotonicity gives $(n+1)c_n\le\sum_{j=0}^n c_j\le C$. Hence $(n+1)|k_n|^2\le C c_n$, and summing gives at most $C^2$.
- [Hilbert–Schmidt operator on ℓ²](../../compact-and-fredholm/hilbert-schmidt-operators/hs-operator.md): the square-summable matrix defines the bounded operator $(Kx)_i=\sum_j k_{i+j}x_j$. With $e_j$ the $j$th standard unit vector, $Ke_j$ is its $j$th column; hence $\sum_j\|Ke_j\|^2=\sum_{i,j}|k_{i+j}|^2$. This is the squared Hilbert–Schmidt norm: for any orthonormal basis $(v_j)$, Parseval and rearrangement of nonnegative terms give $\sum_j\|Kv_j\|^2=\sum_{i,j}|\langle K^*e_i,v_j\rangle|^2=\sum_i\|K^*e_i\|^2$, independently of that basis. Taking square roots gives the claimed bound.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014), §6.3, Problem 6.14, second bullet, printed p. 169: the decreasing-majorant estimate is posed as an exercise there. Lemma 6.11, (6.19)–(6.20), printed p. 165, gives the orthonormal-basis criterion and squared-norm formula. The proof uses zero-based matrix indices.
