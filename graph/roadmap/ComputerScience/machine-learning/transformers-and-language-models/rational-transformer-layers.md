# Rational transformer encoder and decoder layers

Fix $d\ge 1$. Weights and activations have arbitrary rational precision. Pérez, Barceló and Marinković use rational functions with rational coefficients, allowing piecewise choices such as hardmax. Each layer has its own maps $Q,K,V,O:\mathbb Q^d\to\mathbb Q^d$. On a sequence, a map acts on each entry separately. Write $\operatorname{Att}$ for rational attention with the layer's scoring and normalization rules.

For a nonempty input $X=(x_1,\ldots,x_n)$, an **encoder layer** returns the sequence with entries

$$
a_i=x_i+\operatorname{Att}(Q(x_i),K(X),V(X)),\qquad z_i=a_i+O(a_i).
$$

The encoder starts with $X^1=X$. In the source's indexing, for $1\le \ell<L$ it applies encoder layer $\ell$ to $X^\ell$ to get $X^{\ell+1}$. Two final maps $K_e,V_e:\mathbb Q^d\to\mathbb Q^d$ give the external memory $E=(K_e(X^L),V_e(X^L))$.

A **decoder layer** takes $E=(K^e,V^e)$ and a nonempty sequence $Y=(y_1,\ldots,y_k)$. With $Y_i=(y_1,\ldots,y_i)$ it returns the sequence with entries

$$
\begin{aligned}
p_i &= y_i+\operatorname{Att}(Q(y_i),K(Y_i),V(Y_i)),\\
a_i &= p_i+\operatorname{Att}(p_i,K^e,V^e),\\
z_i &= a_i+O(a_i).
\end{aligned}
$$

The decoder starts with $Y^1=Y$. For $1\le\ell<D$ it applies decoder layer $\ell$ with the same $E$ to $Y^\ell$ to get $Y^{\ell+1}$. Its single output $\operatorname{Dec}(E,Y)$ is $F(y_k^D)$, where $F:\mathbb Q^d\to\mathbb Q^d$ takes values in $g(\Gamma)$ for a finite alphabet $\Gamma$ and an embedding $g:\Gamma\to\mathbb Q^d$. The final stage indices $L,D$ are positive integers.

## Depends on

- [Rational attention and averaging over maxima](rational-attention.md)

## Proof depends on

None.

## Sources

- J. Pérez, P. Barceló and J. Marinković, [*Attention is Turing Complete*](https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf), JMLR 22 (2021), §2, p. 3, and §3, equations (4)–(10) and the finite output restriction, pp. 6–7.
